"""How far apart do the top speeds of matter and light drift on a cubic truss? See atoms-test.md. Needs numpy; about a minute."""
import numpy as np

# One-loop change of a fermion's top speed, on a cubic space lattice (spacing 1), time step at (0 = smooth time).
# Inverse propagator iγ·s(p)+M(p); light in the Feynman gauge, photon mass mu as IR cutoff. Returns (Σ_space-Σ_time)/e².
s0=np.eye(2);sx=np.array([[0,1],[1,0]]);sy=np.array([[0,-1j],[1j,0]]);sz=np.diag([1,-1])
G=[np.kron(sx,s0)]+[np.kron(sy,s) for s in (sx,sy,sz)]; I=np.eye(4)
def nodes(n,p=3):
    x,w=np.polynomial.legendre.leggauss(n); t=(x+1)/2; return t**p,w/2*p*t**(p-1)
def matter(r,at,mu,n=20,n0=40):
    t,w=nodes(n); k=np.pi*t; wk=w*np.pi
    t0,w0=nodes(n0)
    if at: q=np.pi/at*t0; wq=w0*np.pi/at
    else: q=t0/(1-t0); wq=w0/(1-t0)**2
    tot=0
    for a,wa in zip(k,wk):
        K0,K2,K3=np.meshgrid(q,k,k,indexing='ij'); W=(wa*wq[:,None,None]*wk[None,:,None]*wk[None,None,:]).ravel()*16/(2*np.pi)**4
        K=[K0.ravel(),np.full(K0.size,a),K2.ravel(),K3.ravel()]
        ss=[np.sin(K[0]*at)/at if at else K[0]]+[np.sin(x) for x in K[1:]]
        M=r*sum(1-np.cos(x) for x in K[1:])+((r*(1-np.cos(K[0]*at))/at) if at else 0)
        kh=[2*np.sin(K[0]*at/2)/at if at else K[0]]+[2*np.sin(x/2) for x in K[1:]]
        D=1/(sum(x*x for x in kh)+mu**2)
        den=sum(x*x for x in ss)+M*M+1e-300
        mat=lambda v,m: 1j*sum(v[i][:,None,None]*G[i] for i in range(4))+np.asarray(m)[...,None,None]*I
        Sp=mat([-x/den for x in ss],M/den)
        one=np.ones_like(a*K[0])
        A=[at]+[1]*3
        def V(i): # vertex at half momentum (loop k, p=0)
            x=K[i]/2
            if i==0 and not at: return 1j*one[:,None,None]*G[0]
            return 1j*np.cos(x*A[i])[:,None,None]*G[i]+r*np.sin(x*A[i])[:,None,None]*I
        def dV(i,nu): # derivative in p
            if i!=nu or (i==0 and not at): return None
            x=K[i]/2
            return A[i]*(-1j*np.sin(x*A[i])[:,None,None]*G[i]+r*np.cos(x*A[i])[:,None,None]*I)
        def dSi(nu):
            if nu==0 and not at: return 1j*one[:,None,None]*G[0]
            return 1j*np.cos(K[nu]*A[nu])[:,None,None]*G[nu]+r*np.sin(K[nu]*A[nu])[:,None,None]*I
        res=[]
        for nu in range(4):
            dS=-Sp@dSi(nu)@Sp; T=0
            for i in range(4):
                v=V(i); T=T+v@dS@v; d=dV(i,nu)
                if d is not None: T=T+d@Sp@v+v@Sp@d
            sig=-np.einsum('nij,ji->n',T,-1j*G[nu]).real/4*D
            if nu or at: sig=sig-0.5*A[nu]**2*D
            res.append((sig*W).sum())
        tot+=(np.array(res[1:]).mean()-res[0])
    return tot

# Change of light's speed from one charged fermion species, space lattice, smooth time. Returns Z_B-Z_E over e² (c²=1+that).
def light(r,m,n):
    t,w=nodes(n); k=np.pi*np.r_[-t[::-1],t]; wk=np.pi*np.r_[w[::-1],w]; h=.05*m+1e-9
    X,Y,Z=np.meshgrid(k,k[n:],k[n:],indexing='ij'); W=wk[:,None,None]*wk[n:][None,:,None]*wk[n:][None,None,:]*4/(2*np.pi)**3
    def vec(x): v=np.array([np.sin(x),np.sin(Y),np.sin(Z),m+r*(3-np.cos(x)-np.cos(Y)-np.cos(Z))]); E=np.sqrt((v*v).sum(0)); return v/E,E
    def chi(h):
        a,Ea=vec(X-h/2); b,Eb=vec(X+h/2); ab=(a*b).sum(0); f=2/(Ea+Eb)
        u=np.zeros_like(a); u[1]=np.cos(Y); u[3]=r*np.sin(Y)
        return f*((a-b)**2).sum(0)/2, f*((u*u).sum(0)*(1+ab)-2*(a*u).sum(0)*(b*u).sum(0))
    e0,b0=chi(0); e,b=chi(h)
    return ((b0-b)*W).sum()/h**2, (e*W).sum()/h**2

if __name__=='__main__':
    e2=4*np.pi/137.036
    print('space and time alike:',f'{e2*matter(1,1,.1,18,36):+.1e}','(must be 0)',flush=True)
    for r in (.5,1,2):
        m=e2*matter(r,0,.05,18,36); z,e=light(r,.005,40); l=e2*(z-e)/2
        print(f'smooth time, r={r}: matter {m:+.2%}  light {l:+.2%}  matter minus light {m-l:+.2%}',flush=True)
