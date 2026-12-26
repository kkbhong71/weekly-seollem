# 빌드: page.html(화면) + engine.js(엔진) + 당첨번호 CSV → 단일 HTML 파일
# 실행: python build.py new_1255.csv    (매주 다시 빌드할 필요는 없다. 앱이 새 CSV를 읽는다)
import csv, os, sys
here = os.path.dirname(os.path.abspath(__file__))
A = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrs'          # 번호 1~45를 글자 하나로 압축
rows = sorted(csv.DictReader(open(sys.argv[1], encoding='utf-8-sig')), key=lambda r: int(r['round']))
assert [int(r['round']) for r in rows] == list(range(1, len(rows) + 1)), '1회부터 빠짐없이 있어야 합니다'
data = ''.join(A[n - 1] for r in rows for n in sorted(int(r[f'num{i}']) for i in range(1, 7)))
read = lambda f: open(os.path.join(here, f), encoding='utf-8').read()
out = read('page.html').replace('/*__ENGINE__*/', read('engine.js')).replace('__DATA__', data)
open(os.path.join(here, 'index.html'), 'w', encoding='utf-8').write(out)
print('index.html', len(out.encode()), 'bytes', len(rows), '회차')
