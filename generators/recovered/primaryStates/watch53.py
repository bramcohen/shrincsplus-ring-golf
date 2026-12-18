import subprocess, pathlib, time
p=pathlib.Path("Uniform2753Parity.lean.log")
for _ in range(360):
 if p.exists() and 'error' in p.read_text():raise SystemExit('Parity failed')
 if p.with_suffix('').with_suffix('.olean').exists() and 'sameSources' in p.read_text():break
 time.sleep(5)
else: raise SystemExit('timeout')
subprocess.run(['python3','-B','/tmp/primaryStates/migrate53.py'],check=True)
subprocess.run(['python3','-B','uniform2753_replay.py','Placement','Evidence','Parity'],check=True)
