from pathlib import Path
s=Path("audit.cpp").read_text().split('void verify_cache()')[0]
s=s.replace('vector<word> values;', 'vector<word> values; vector<int> limits;')
s=s.replace('fetchList(in,b);','fetchList(in,x.limits);')
Path('proper.inc').write_text(s)
