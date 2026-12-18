"""At an account stop, hold primary dispatchers. Never stop a running Lean lock holder."""
import json,os,signal,subprocess,sys,time
from pathlib import Path
state=Path(__file__).with_name('held.json')
def dispatchers():
    rows=subprocess.check_output(['ps','-axo','pid,command'],text=True)
    for row in rows.strip().splitlines()[1:]:
        parts=row.lstrip().split(None,1)
        if len(parts)!=2:continue
        pid,command=parts
        if (command.startswith('bash /tmp/primaryStates/importMath.sh Uniform2753')
                or (int(pid)==26826 and 'Uniform2753DraftEmit.py' in command)):
            yield int(pid),command
if sys.argv[1] in ('pause','drain'):
    if not state.exists():state.write_text('[]')
    held=json.loads(state.read_text()) if state.exists() else []
    for pid,cmd in dispatchers():
        try:os.kill(pid,signal.SIGSTOP)
        except ProcessLookupError:continue
        
        if [pid,cmd] not in held:held.append([pid,cmd])
    state.write_text(json.dumps(held,indent=2))
    print('held',len(held))
elif sys.argv[1]=='resume':
    live=dict(dispatchers())
    for pid,cmd in json.loads(state.read_text()):
        if live.get(pid)==cmd:os.kill(pid,signal.SIGCONT)
    state.unlink(missing_ok=True)
else:print(len(dict(dispatchers())))
