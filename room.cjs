const http = require('node:http');
const os = require('node:os');
const crypto = require('node:crypto');

const codespaceOrigin = process.env.CODESPACES === 'true'
  ? 'https://'+process.env.CODESPACE_NAME+'-3000.'+process.env.GITHUB_CODESPACES_PORT_FORWARDING_DOMAIN
  : null;
const port = codespaceOrigin ? 3000 : Number(process.env.PORT || 0);
const addresses = Object.values(os.networkInterfaces()).flat()
  .filter(entry => entry.family === 'IPv4' && !entry.internal)
  .map(entry => entry.address);
let joinUrls = [];
const secret = crypto.randomUUID();
const players = new Map();
const range = (n, start = 0) => Array.from({length:n}, (_, i) => i + start);
const shuffle = values => {
  for (let i = values.length - 1; i > 0; i--) {
    const j = crypto.randomInt(i + 1);
    [values[i],values[j]] = [values[j],values[i]];
  }
  return values;
};
const card = () => {
  const cols = range(5).map(c => shuffle(range(15, 1 + c * 15)));
  return range(25).map(i => i === 12 ? null : cols[i % 5][Math.floor(i / 5)]);
};
const lines = [
  ...range(5).map(row => range(5).map(col => row * 5 + col)),
  ...range(5).map(col => range(5).map(row => row * 5 + col)),
  range(5).map(i => i * 6), range(5).map(i => 4 + i * 4)
];
let deck, called, placements, pending, rankLimit = 3, round = 0;
const drawDuration = 4200;
function reset() {
  deck = shuffle(range(75, 1));
  called = [];
  placements = [];
  pending = null;
  round++;
  for (const player of players.values()) {
    player.card = card();
    player.marked = [12];
    player.rank = null;
  }
}
reset();
function reveal() {
  if (pending && Date.now() >= pending.revealAt) {
    called.push(pending.number);
    pending = null;
    for (const player of players.values()) {
      const index = player.card.indexOf(called.at(-1));
      if (index >= 0) player.marked.push(index);
    }
    recordPlacements();
  }
}
function recordPlacements() {
  const finishers = [];
  for (const player of players.values()) {
    if (player.rank) continue;
    const completed = lines.filter(line => line.every(index => player.marked.includes(index)));
    if (completed.length) finishers.push({player,count:completed.length});
  }
  // Players completing bingo on the same draw have equal timing.
  for (const {player,count} of shuffle(finishers)) {
    if (placements.length >= rankLimit) break;
    player.rank = placements.length + 1;
    placements.push({name:player.name,rank:player.rank,lines:count});
  }
  if (placements.length >= rankLimit && pending) {
    deck.push(pending.number);
    pending = null;
  }
}
function reachList() {
  if (placements.length >= rankLimit) return [];
  return [...players.values()].flatMap(player => {
    if (player.rank) return [];
    const gaps = lines.map(line => line.filter(index => !player.marked.includes(index)));
    const numbers = [...new Set(gaps.filter(gap => gap.length === 1).map(([index]) => player.card[index]))];
    return numbers.length ? [{name:player.name,numbers:numbers.sort((a,b)=>a-b)}] : [];
  });
}

// QR Model 2 version 4-L has one block of 80 data and 20 parity codewords.
function qrSvg(url) {
  const data = Buffer.from(url);
  if (data.length > 78) throw Error('QR URL too long');
  const bits = [];
  const append = (number, count) => {
    for (let i = count - 1; i >= 0; i--) bits.push((number >>> i) & 1);
  };
  append(4,4);
  append(data.length,8);
  for (const byte of data) append(byte,8);
  append(0,4);
  while (bits.length % 8) bits.push(0);
  const words = [];
  for (let i = 0; i < bits.length; i += 8) {
    words.push(bits.slice(i,i+8).reduce((value, bit) => value * 2 + bit, 0));
  }
  while (words.length < 80) {
    const pad = (words.length - bits.length / 8) % 2;
    words.push(pad ? 17 : 236);
  }
  const multiply = (left,right) => {
    let result = 0;
    while (right) {
      if (right & 1) result ^= left;
      right >>>= 1;
      left = (left << 1) ^ (left & 128 ? 285 : 0);
    }
    return result;
  };
  let polynomial = [1], root = 1;
  for (let i = 0; i < 20; i++) {
    const next = [...polynomial,0];
    polynomial.forEach((value,j) => { next[j+1] ^= multiply(value,root); });
    polynomial = next;
    root = multiply(root,2);
  }
  const division = [...words,...Array(20).fill(0)];
  for (let i = 0; i < words.length; i++) {
    const factor = division[i];
    polynomial.forEach((value,j) => { division[i+j] ^= multiply(value,factor); });
  }
  const payload = [...words,...division.slice(80)];
  const size = 33;
  const grid = range(size).map(() => Array(size).fill(null));
  const set = (x,y,value) => {
    if (x >= 0 && y >= 0 && x < size && y < size) grid[y][x] = !!value;
  };
  for (const [cx,cy] of [[3,3],[29,3],[3,29]]) {
    for (let y=-4;y<=4;y++) for (let x=-4;x<=4;x++) {
      const d = Math.max(Math.abs(x),Math.abs(y));
      set(cx+x,cy+y,d !== 2 && d !== 4);
    }
  }
  for (let i=8;i<size-8;i++) {
    set(6,i,i%2===0);
    set(i,6,i%2===0);
  }
  for (let y=-2;y<=2;y++) for (let x=-2;x<=2;x++) {
    set(26+x,26+y,Math.max(Math.abs(x),Math.abs(y))!==1);
  }
  const format = 0x77c4; // Level L, mask 0, including BCH and fixed XOR mask.
  const formatBit = i => (format >>> i) & 1;
  for (let i=0;i<6;i++) set(8,i,formatBit(i));
  set(8,7,formatBit(6));
  set(8,8,formatBit(7));
  set(7,8,formatBit(8));
  for (let i=9;i<15;i++) set(14-i,8,formatBit(i));
  for (let i=0;i<8;i++) set(size-1-i,8,formatBit(i));
  for (let i=8;i<15;i++) set(8,size-15+i,formatBit(i));
  set(8,size-8,true);
  let index=0, upward=true;
  for (let right=size-1;right>=1;right-=2) {
    if (right===6) right--;
    for (let i=0;i<size;i++) {
      const y=upward?size-1-i:i;
      for (const x of [right,right-1]) {
        if (grid[y][x] !== null) continue;
        const bit = (payload[index >>> 3] >>> (7 - index % 8)) & 1;
        set(x,y,bit ^ ((x+y)%2===0));
        index++;
      }
    }
    upward=!upward;
  }
  const path = grid.flatMap((row,y) => row.map((on,x) => on ? 'M'+(x+4)+' '+(y+4)+'h1v1h-1z' : '')).join('');
  const extent = size + 8;
  return '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 '+extent+' '+extent+'" shape-rendering="crispEdges"><rect width="'+extent+'" height="'+extent+'" fill="white"/><path d="'+path+'"/></svg>';
}

const cookie = (req, name) => req.headers.cookie?.split('; ').find(part => part.startsWith(name + '='))?.slice(name.length + 1);
const isLocal = req => ['127.0.0.1','::1','::ffff:127.0.0.1'].includes(req.socket.remoteAddress);
const hostCookie = req => cookie(req,'host') === secret;
function respond(res, code, content, type = 'application/json; charset=utf-8') {
  res.writeHead(code, {'Content-Type':type,'Cache-Control':'no-store','X-Content-Type-Options':'nosniff'});
  res.end(type.startsWith('application/json') ? JSON.stringify(content) : content);
}
async function json(req) {
  let text = '';
  for await (const part of req) {
    text += part;
    if (text.length > 4096) throw Error('요청이 너무 커요.');
  }
  return JSON.parse(text);
}
const page = require('node:fs').readFileSync(require('node:path').join(__dirname,'room.html'),'utf8');
async function handle(req,res,publicOnly = false) {
  const url = new URL(req.url,'http://localhost');
  const route = url.pathname;
  try {
    reveal();
    const hostAccess = !publicOnly && (codespaceOrigin ? hostCookie(req) : isLocal(req));
    if (req.method === 'GET') {
      if (codespaceOrigin && route === '/host' && url.searchParams.get('key') === secret) {
        res.writeHead(303, {
          Location:'/host',
          'Set-Cookie':'host='+secret+'; Path=/; HttpOnly; SameSite=Lax; Secure',
          'Referrer-Policy':'no-referrer',
          'Cache-Control':'no-store'
        }).end();
        return;
      }
      if (route === '/screen') {
        res.writeHead(302,{Location:hostAccess?'/host':'/join'}).end();
        return;
      }
      if (['/','/host','/join'].includes(route)) {
        if ((route === '/' || route === '/host') && !hostAccess) {
          res.writeHead(302, {Location:'/join'}).end();
          return;
        }
        if (!codespaceOrigin && (route === '/' || route === '/host')) {
          res.setHeader('Set-Cookie','host='+secret+'; Path=/; HttpOnly; SameSite=Strict');
        }
        return respond(res,200,page,'text/html; charset=utf-8');
      }
      if (route === '/qr') {
        const target = joinUrls[Number(url.searchParams.get('network'))];
        return target ? respond(res,200,qrSvg(target),'image/svg+xml') : respond(res,404,{error:'주소를 찾을 수 없어요.'});
      }
      if (route === '/state') {
        const player = players.get(cookie(req,'player'));
        return respond(res,200,{
          round, called, placements, rankLimit, drawing:!!pending, drawDuration,
          drawRemaining:pending ? Math.max(0,pending.revealAt-Date.now()) : 0,
          joinUrls:hostAccess?joinUrls:[], playerCount:players.size, reach:hostAccess?reachList():[],
          player:player && {name:player.name,card:player.card,marked:player.marked,rank:player.rank}
        });
      }
    }
    if (req.method === 'POST') {
      if (codespaceOrigin && req.headers['content-type']?.split(';')[0] !== 'application/json') {
        return respond(res,415,{error:'JSON 요청만 받을 수 있어요.'});
      }
      const input = await json(req);
      if (route === '/join') {
        if (players.has(cookie(req,'player'))) return respond(res,200,{ok:true});
        const name = typeof input.name === 'string' ? input.name.trim() : '';
        if (!name || name.length > 20) return respond(res,400,{error:'닉네임을 1~20자로 입력하세요.'});
        if (players.size >= 500) return respond(res,409,{error:'참가 인원이 가득 찼어요.'});
        const id = crypto.randomUUID();
        reveal();
        const board = card();
        const marked = board.flatMap((number,index)=>number===null||called.includes(number)?[index]:[]);
        players.set(id,{name,card:board,marked,rank:null});
        recordPlacements();
        res.setHeader('Set-Cookie','player='+id+'; Path=/; HttpOnly; SameSite=Strict'+(publicOnly||codespaceOrigin?'; Secure':''));
        return respond(res,200,{ok:true});
      }
      if (['/draw','/reset','/settings'].includes(route)) {
        if (!hostAccess || !hostCookie(req)) return respond(res,403,{error:'진행자만 사용할 수 있어요.'});
        reveal();
        if (route === '/settings') {
          if (called.length || pending) return respond(res,409,{error:'추첨이 시작됐어요. 새 라운드에서 순위를 설정하세요.'});
          if (!Number.isInteger(input.rankLimit) || input.rankLimit < 1 || input.rankLimit > 10) {
            return respond(res,400,{error:'1위부터 10위까지 설정할 수 있어요.'});
          }
          rankLimit = input.rankLimit;
        } else if (route === '/reset') reset();
        else if (!pending && placements.length < rankLimit && deck.length) {
          pending = {number:deck.pop(),revealAt:Date.now()+drawDuration};
        }
        return respond(res,200,{ok:true});
      }
      if (route === '/mark') {
        const id = cookie(req,'player');
        const player = players.get(id);
        const i = input.index;
        if (!player) return respond(res,403,{error:'먼저 빙고방에 참가하세요.'});
        if (input.round !== round || placements.length >= rankLimit) return respond(res,409,{error:'현재 라운드가 종료되었거나 바뀌었어요.'});
        if (player.rank) return respond(res,200,{ok:true});
        if (!Number.isInteger(i) || i < 0 || i >= 25 || !called.includes(player.card[i])) {
          return respond(res,400,{error:'아직 뽑히지 않은 번호예요.'});
        }
        return respond(res,200,{ok:true});
      }
    }
    respond(res,404,{error:'페이지를 찾을 수 없어요.'});
  } catch {
    respond(res,400,{error:'요청을 처리하지 못했어요.'});
  }
}
const server = http.createServer((req,res)=>handle(req,res));
server.on('error',error => {
  console.error(error.code === 'EADDRINUSE' ? '포트 '+port+'가 이미 사용 중입니다.' : error.message);
  process.exitCode = 1;
});
server.listen(port,'0.0.0.0',() => {
  const actualPort = server.address().port;
  const local = 'http://127.0.0.1:' + actualPort;
  if (codespaceOrigin) {
    joinUrls = [codespaceOrigin+'/join'];
    console.log('Host (private, do not share): '+codespaceOrigin+'/host?key='+secret);
    console.log('Join: '+joinUrls[0]);
    return;
  }
  joinUrls = (addresses.length ? addresses.map(ip => 'http://' + ip + ':' + actualPort) : [local])
    .map(origin => origin + '/join');
  console.log('Host: '+local+'/host');
  for (const target of joinUrls) console.log('Join: '+target);
  if (process.env.BINGO_TUNNEL_EXE) {
    const publicServer = http.createServer((req,res)=>handle(req,res,true));
    publicServer.listen(0,'127.0.0.1',() => {
      const {spawn} = require('node:child_process');
      const tunnel = spawn(process.env.BINGO_TUNNEL_EXE,[
        'tunnel','--protocol','http2','--url','http://127.0.0.1:'+publicServer.address().port
      ],{windowsHide:true});
      let output = '';
      const receive = chunk => {
        process.stderr.write(chunk);
        output = (output+chunk).slice(-4096);
        const origin = output.match(/https:\/\/[a-z0-9-]+\.trycloudflare\.com/)?.[0];
        if (origin && !joinUrls.includes(origin)) {
          joinUrls = [origin,...joinUrls];
          console.log('Internet: '+origin+'/join');
        }
      };
      tunnel.stderr.on('data',receive);
      tunnel.stdout.on('data',receive);
      tunnel.on('error',error=>console.error(error.message));
      tunnel.on('exit',()=>{
        joinUrls = joinUrls.filter(url=>!url.startsWith('https:'));
        publicServer.close();
      });
      process.on('exit',()=>tunnel.kill());
    });
  }
  if (process.argv.includes('--open') && process.platform === 'win32') {
    const browser = require('node:child_process').spawn('rundll32.exe',['url.dll,FileProtocolHandler',local+'/host'],{stdio:'ignore',windowsHide:true});
    browser.on('error',() => console.log('Open the Host URL in your browser.'));
  }
});

