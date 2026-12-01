# Neuer Bereich: Ganzzeilen-Test |E|<D+M verletzt (Endpunktkriterium greift nicht),
# aber alle Spalten der feinsten Zerlegung erfuellen |E_k|<M_k+D_k.
import random, spaltentest as s
O=s.ops(1); random.seed(7)
for L,bias in ((24,0.5),(32,0.5),(40,0.5),(40,0.8),(60,0.7),(60,0.85)):
    n=whole=fine=0; ex=None
    for _ in range(40000):
        c1=''.join('B' if random.random()<bias else 'A' for _ in range(L))
        # w2: Bloecke von c1 lokal vertauschen, damit Spalten kurz bleiben
        l=list(c1); i=0
        while i<L-3:
            j=min(L,i+random.randint(2,6)); seg=l[i:j]; random.shuffle(seg); l[i:j]=seg; i=j
        c2=''.join(l)
        if c1==c2: continue
        n+=1
        t1,t2=s.total(c1,O),s.total(c2,O)
        if abs(t2[2]-t1[2])<t1[0]+t1[1]: continue
        whole+=1
        if s.columns_ok(c1,c2,O,s.cuts(c1,c2)):
            fine+=1; ex=ex or (c1,c2)
    print('L=%d B-Anteil=%.2f: Paare=%d, Ganzzeile verletzt=%d, davon Spalten alle ok=%d'%(L,bias,n,whole,fine),flush=True)
    if ex: print('   Beispiel:',ex)
