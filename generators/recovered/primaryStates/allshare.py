from pathlib import Path
import time,subprocess,zipfile
base = Path('/tmp/primaryStates/maxima')
keys=[f'{u}_{q}' for u in [16,32,64] for q in range(7,29)]
for key in keys:
    while not (base/f'prof_{key}').exists() or not (base/f'unpruned_{key}').exists():
        time.sleep(10)
with zipfile.ZipFile('Uniform2753GridData.zip','w',compression=zipfile.ZIP_DEFLATED) as z:
    for key in keys:
        for name in ['prof_'+key,'unpruned_'+key]:
            info=zipfile.ZipInfo(name)
            z.writestr(info,(base/name).read_bytes(),compress_type=zipfile.ZIP_DEFLATED)
subprocess.run(['python3','-BS','Uniform2753GridSharing.py','Uniform2753GridData.zip'],check=True)
