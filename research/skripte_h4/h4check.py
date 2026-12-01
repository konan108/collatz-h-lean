# Unabhaengige Pruefung von H1-H4 (Hoehenfortpflanzung, Familienausschluss)
import random, math
from fractions import Fraction as F
al = math.log(3)/math.log(4)

def run_traj(x, maxsteps=400):
    """deterministische legale H-Bahn: A wenn 4|x, sonst B wenn 8|9x+1, sonst Stop. Liefert Liste (Buchstabe, Zustand vorher)."""
    w=[]; xs=[x]
    for _ in range(maxsteps):
        if x%4==0: x=3*x//4; w.append('A')
        elif (9*x+1)%8==0: x=(9*x+1)//8; w.append('B')
        else: break
        xs.append(x)
    return w,xs

def runs(w,xs):
    """zerlege in B-Laeufe (Tal x_i, Gipfel y_i, Laenge k) und folgende A-Laeufe l; nur vollstaendige Paare B^k A^l"""
    out=[]; i=0; n=len(w)
    while i<n and w[i]=='A': i+=1
    while i<n:
        j=i
        while j<n and w[j]=='B': j+=1
        k=j-i
        m=j
        while m<n and w[m]=='A': m+=1
        l=m-j
        if m<n or (m==n and False): out.append((xs[i],xs[j],k,l,xs[m]))
        i=m
    return out

random.seed(3)
# H1/H2: auf vielen legalen Bahnen
nH1=nH2=bad1=bad2=0; ident=0; bad_id=0
for trial in range(20000):
    K=random.randint(1,12)
    x=8**K*random.randint(1,10**6)-1 if random.random()<.7 else random.randint(1,10**9)
    w,xs=run_traj(x)
    R=runs(w,xs)
    for (vx,vy,k,l,nx) in R:
        # H1
        nH1+=1
        if F(vy+1)!=F(9,8)**k*(vx+1) or (vx+1)%(8**k)!=0 or vy<9**k-1: bad1+=1
        # H2
        if l>=1:
            nH2+=1
            if nx < vy**al*(1-1e-12) or vy%(4**l)!=0: bad2+=1
    # Produktidentitaet auf offenem Stueck: x_end/x_start = (3^q/2^p) * prod (1+1/x_i)/(1+1/y_i)
    if R:
        Rt=R; start=Rt[0][0]; end=Rt[-1][4]
        p=sum(2+0 if c=='A' else 3 for c in w)  # nur Gesamtwort; wir nehmen Teilwort ab erstem B bis Ende des letzten Paares
        # Teilwort exakt
        first=w.index('B') if 'B' in w else None
        tot_q=tot_p=0
        # Laufe nachrechnen aus runs
        pp=qq=0
        for (vx,vy,k,l,nx) in Rt: pp+=3*k+2*l; qq+=2*k+l
        prod=F(1)
        for (vx,vy,k,l,nx) in Rt: prod*=F(vx+1,vx)/F(vy+1,vy)
        lhs=F(end,start); rhs=F(3**qq,2**pp)*prod
        ident+=1
        if lhs!=rhs: bad_id+=1
print('H1 geprueft an %d Laeufen, Verletzungen %d'%(nH1,bad1))
print('H2 geprueft an %d Paaren, Verletzungen %d'%(nH2,bad2))
print('Produktidentitaet an %d Bahnen, Verletzungen %d'%(ident,bad_id))

# H3: Tal nach langem Lauf, d Schritte weiter
bad3=n3=0
for trial in range(20000):
    K=random.randint(3,14); x=8**K*random.randint(1,10**7)-1
    w,xs=run_traj(x); R=runs(w,xs)
    if not R or R[0][2]<K: continue
    for d,(vx,vy,k,l,nx) in enumerate(R[:6],start=0):
        if d==0: continue
        n3+=1
        if vx < (9**K-1)**(al**d)*(1-1e-12): bad3+=1
print('H3 geprueft an %d Talwerten, Verletzungen %d'%(n3,bad3))
