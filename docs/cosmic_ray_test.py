"""Usage: python3 cosmic_ray_test.py dataSummarySD1500.csv. The test fixed in docs/cosmic-ray-test.md (commit d4bfac8), run on Auger's public SD1500 hybrids."""
import csv, sys, numpy as np
rows=[r for r in csv.DictReader(open(sys.argv[1])) if r['fd_totalEnergy'] not in ('','0') and r['sd_s38'] not in ('','0')]
def events(flag):
    ev={}
    for r in rows:
        if flag and r[flag]!='1': continue
        ev.setdefault(r['id'],[]).append((float(r['fd_totalEnergy']),float(r['sd_s38']),float(r['sd_energy'])))
    return np.log10(np.array([np.mean(v,0) for v in ev.values()]))
def run(d,lo=.4,cut=1.0,boot=4000,seed=1):
    def stat(d):
        E,S,G=d.T; a=(G>=lo)&(G<cut); b=G>=cut
        if a.sum()<5 or b.sum()<2: return np.nan
        p=np.polyfit(S[a],E[a],1); return (E[b]-np.polyval(p,S[b])).mean()
    rng=np.random.default_rng(seed); B=[stat(d[rng.integers(0,len(d),len(d))]) for _ in range(boot)]
    G=d[:,2]; p=np.polyfit(d[(G>=lo)&(G<cut),1],d[(G>=lo)&(G<cut),0],1)
    return ((G>=lo)&(G<cut)).sum(),(G>=cut).sum(),p[0],stat(d),np.nanstd(B),10**d[G>=cut,0].mean()
print('hybrid rows',len(rows))
for name,f in (('calibration-quality (hdCalib)','fd_hdCalibEye'),('all hybrids',None),('spectrum-quality','fd_hdSpectrumEye'),('Xmax-quality','fd_hdXmaxEye')):
    print(name,'fit n=%d, high n=%d, slope %.3f, Delta = %+.4f +- %.4f, mean high E %.1f EeV'%run(events(f)))
c=events('fd_hdCalibEye'); a=events(None)
print('lowest telescope energy, EeV: calib %.2f, all %.2f'%(10**c[:,0].min(),10**a[:,0].min()))
# What would the truss have done to this very test? Shrink each telescope energy by the predicted bias, then repeat.
EP=1.220890e28; me=5.10999e5
def bias(lgE,A,M):   # log10(true/seen), Eq. 19 of arXiv:2608.05106, lgE in log10 EeV
    return 0.0241*np.log(1+np.exp((lgE-1-np.log10(np.sqrt(me*M)/1e19)-np.log10(A)-1.43)/0.211))
d0=run(a)[3]
for tag,M in (('electrons lag too',1.478*12**.5*EP),('light only',12**.5*EP),('paper limit',7e27)):
    for A in (1,4,14):
        b=a.copy(); b[:,0]-=bias(a[:,2],A,M); hi=a[:,2]>=1
        print(tag,'A=%d'%A,'raw dip %.4f, expected shift in Delta %+.4f'%(-bias(a[hi,2],A,M).mean(),run(b,boot=2)[3]-d0))
for lo,cut in ((.4,1.),(.5,1.),(.4,1.1),(.3,1.)): print(lo,cut,'n=%d,%d slope %.3f Delta %+.4f +- %.4f'%run(a,lo,cut)[:5])
