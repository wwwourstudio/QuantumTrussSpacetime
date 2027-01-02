"""The atoms test with real ticks. See atoms-test.md. Needs numpy; about a minute.

Light moves by the leapfrog rule. At each tick matter feels the field and moves for one tick. Results are to first order in alpha.
"""
import numpy as np
from atoms_test import matter,light

def om(kh,h): return kh if h==0 else 2/h*np.arcsin(np.minimum(1,h*kh/2))
def beta2(kh,h): return 1/(2*kh) if h==0 else h/(2*np.sin(om(kh,h)*h))
def F(D,kh,h): # second-order shift: kicked at ticks; D = energy released by matter
    w=om(kh,h)
    if h==0: return beta2(kh,0)/(D-w)
    D=np.where(abs(D)<1e-6,1e-6,D); x=D*h
    a=np.where(abs(x)<1e-2, D*h*h/6*(1-x*x/20), 1/D-np.sin(x)/(x*D))   # h/D - sin/D^2, over h
    return beta2(kh,h)*(a+2*np.sin(x/2)**2/(x*D)/np.tan((D-w)*h/2))
def toy():
    def expm(m): w,u=np.linalg.eigh(1j*m); return (u*np.exp(-1j*w))@u.conj().T
    h=.5;k=1.1;e=.02;E=.7
    w=k
    N=60; a=np.diag(np.sqrt(np.arange(1,N)),1); X=(a+a.T)/np.sqrt(2*w); P=(a-a.T)*np.sqrt(w/2)/1j
    sx=np.array([[0,1],[1,0]]);sz=np.diag([E/2,-E/2]); I=np.eye(N);I2=np.eye(2)
    def q(e):
        K=expm(-1j*h/2*np.kron(P@P/2,I2)); V=expm(-1j*h*(np.kron(k*k*X@X/2,I2)+np.kron(I,sz)+e*np.kron(X,sx)))
        v,U=np.linalg.eig(K@V@K); ph=-np.angle(v)/h; out=[]
        vac=np.zeros(N); vac[0]=1
        for s in (0,1):
            t=np.kron(vac,np.eye(2)[s]); i=np.argmax(abs(t@U)); out.append(ph[i])
        return np.array(out)
    print('check on a small system: exact',((q(e)-q(0))/e**2).round(4),' formula',F(np.array([E,-E]),k,h).round(4))
sg=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]]); al=[np.kron([[0,1],[1,0]],s) for s in sg]; be=np.kron([[1,0],[0,-1]],np.eye(2)); I=np.eye(4)
P0=(I+al[0])/4 # average over the two states moving along +x
def gl(n,pw=3):
    x,w=np.polynomial.legendre.leggauss(n); t=(x+1)/2; return t**pw,w/2*pw*t**(pw-1)
def seg(a,b,n): # graded to a
    t,w=gl(n); return a+(b-a)*t,abs(b-a)*w
def grid(p,n):
    parts=[seg(0,np.pi,n),seg(0,-abs(p)/2,n//2),seg(-abs(p),-abs(p)/2,n//2),seg(-abs(p),-np.pi,n)]
    return np.concatenate([a for a,_ in parts]),np.concatenate([b for _,b in parts])
def sig(p,h,r,kx,wx,ky,wy,coul):
    tot=0
    for x,w in zip(kx,wx):
        Y,Z=[a.ravel() for a in np.meshgrid(ky,ky,indexing='ij')]; W=(w*wy[:,None]*wy[None,:]).ravel()*4/(2*np.pi)**3
        K=[np.full(Y.size,x),Y,Z]; q=[K[0]+p,Y,Z]; kh=[2*np.sin(c/2) for c in K]; k2=sum(c*c for c in kh); kk=np.sqrt(k2)
        M=r*sum(1-np.cos(c) for c in q); s=[np.sin(c) for c in q]; Eq=np.sqrt(sum(c*c for c in s)+M*M)
        H=(sum(s[i][:,None,None]*al[i] for i in range(3))+M[:,None,None]*be)/Eq[:,None,None]
        mid=[K[0]/2+p,K[1]/2,K[2]/2]
        J=[np.cos(mid[i])[:,None,None]*al[i]+r*np.sin(mid[i])[:,None,None]*be for i in range(3)]
        def ex(a,b): # <a Pp b>,<a Pm b>
            t=np.einsum('ij,njk,nki->n',P0,a,b).real; u=np.einsum('ij,njk,nkl,nli->n',P0,a,H,b).real
            return (t+u)/2,(t-u)/2
        pp=pm=0
        for i in range(3):
            a,b=ex(J[i],J[i]); pp=pp+a; pm=pm+b
        L=sum(kh[i][:,None,None]*J[i] for i in range(3)); a,b=ex(L,L); pp=pp-a/k2; pm=pm-b/k2
        hs=(h,) if coul else (h,0); v=0
        for g,hh in zip((1,-1),hs):
            v=v+g*(pp*F(p-Eq,kk,hh)-pm*F(-p-Eq,kk,hh)-.5*np.sin(p)*(1-kh[0]**2/k2)*beta2(kk,hh))
        if coul: u=np.einsum('ij,njk,ki->n',P0,H,I).real; v=v+.5*u/k2
        tot+=(v*W).sum()
    return tot
def matter_shift(h,r,n=16,p=.02): # change of slope from smooth time to ticks h
    t,w=seg(0,np.pi,n); kx=np.r_[-t,t]; wx=np.r_[w,w]
    return (sig(p,h,r,kx,wx,t,w,0)-sig(-p,h,r,kx,wx,t,w,0))/(2*p)
def smooth(p,r,n):
    kx,wx=grid(p,n); t,w=seg(0,np.pi,n); return sig(p,0,r,kx,wx,t,w,1)/p
def light_shift(h,r,n=40):
    t,w=gl(n,1); k=np.pi*t; X,Y,Z=np.meshgrid(k,k,k,indexing='ij'); W=np.pi**3*w[:,None,None]*w[None,:,None]*w[None,None,:]*8/(2*np.pi)**3
    M=r*(3-np.cos(X)-np.cos(Y)-np.cos(Z)); E=np.sqrt(np.sin(X)**2+np.sin(Y)**2+np.sin(Z)**2+M*M)
    u2=np.cos(Y)**2+(r*np.sin(Y))**2; au=(np.sin(Y)*np.cos(Y)+M*r*np.sin(Y))/E; c=2*u2-2*au**2
    y=E*h; S=h*h/4*(1/y**2-1/(y*np.tan(y))) # Σ 1/((2πj/h)²-4E²) over whole j≠0
    dZ=-(2*c/(2*E)*S*W).sum()  # (χ(Ω)-χ(0))/Ω² = (2c/2E)·1/(4E²-Ω²)
    return -dZ/2
if __name__=='__main__':
    e2=4*np.pi/137.036; toy()
    print('smooth time, by this method:',round(smooth(.1,1,24),3),' by atoms_test.py:',round(matter(1,0,.05,18,36),3),flush=True)
    for r,hs in ((.25,(.2,.577)),(.5,(.2,.5)),(1,(.2,.35))):
        z,e=light(r,.005,40); g=matter(r,0,.05,18,36)-(z-e)/2; print(f'r={r}: smooth time {e2*g:+.2%}',flush=True)
        for h in hs: print(f'   tick {h}: {e2*(g+matter_shift(h,r)-light_shift(h,r)):+.2%}',flush=True)
