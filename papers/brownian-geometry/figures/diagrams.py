"""Original vector artwork for the exit probability proof. Requires Python and ReportLab."""
from math import sin,cos,pi
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab import rl_config

# Write compressed binary streams so that version control treats plates as PDFs.
rl_config.useA85 = 0

def color(a):
    return HexColor(a) if isinstance(a,str) else a
ink="#16151a"
gray="#535056"
wine="#971b32"
white='#ffffff'
def new(name,width,height):
    global C
    C=Canvas(name+'.pdf',pagesize=(width,height),invariant=True,pageCompression=1)
    C.setCreator('Vector diagrams')
    C.setTitle(name)
    C.setLineCap(1)
    C.setLineJoin(1)
def line(pts,c=ink,width=.6,dash=None):
    if dash: C.setDash(dash)
    C.setStrokeColor(color(c))
    C.setLineWidth(width)
    p=C.beginPath()
    p.moveTo(*pts[0])
    for xy in pts[1:]: p.lineTo(*xy)
    C.drawPath(p,stroke=1,fill=0)
    if dash: C.setDash()
def face(pts,c,edge=None,lw=.12):
    C.setFillColor(color(c))
    C.setStrokeColor(color(edge or c))
    C.setLineWidth(lw)
    p=C.beginPath()
    p.moveTo(*pts[0])
    for xy in pts[1:]: p.lineTo(*xy)
    p.close()
    C.drawPath(p,stroke=1,fill=1)
def dot(p,r=1.6,c=ink,e=white):
    C.setFillColor(color(c))
    C.setLineWidth(.7)
    C.setStrokeColor(color(e))
    C.circle(*p,r,stroke=1,fill=1)
def span(a,b,n=40): return [a+(b-a)*i/n for i in range(n+1)]

# All strokes are original paths. These tools vary line weight along a stroke,
# and draw hatches, points and open arrowheads in the coordinates of the surfaces.
from random import Random
def add(p,q): return (p[0]+q[0],p[1]+q[1])
def mul(p,s): return (p[0]*s,p[1]*s)
def lerp(p,q,t):return add(mul(p,1-t),mul(q,t))
def unit(p):
    d=max(1e-8,(p[0]**2+p[1]**2)**.5)
    return mul(p,1/d)
def flow(path,w=1,c=ink,taper=0,rough=.052):
    phase=path[0][0]/11+path[0][1]/7
    a,b=[],[]
    for i,p in enumerate(path):
        t=i/max(1,len(path)-1)
        dx,dy=unit(add(path[min(i+1,len(path)-1)],mul(path[max(i-1,0)],-1)))
        n=(-dy,dx)
        l=w*(.91+.135*sin(t*12+phase)+.055*cos(t*31-phase))*(1-.94*t**2 if taper==1 else (1-.92*(1-t)**2 if taper==-1 else 1))
        m=rough*(.6*cos(24*t+phase)+.7*sin(13*t+phase)+.22*sin(59*t))
        a.append(add(p,mul(n,m+l/2)))
        b.append(add(p,mul(n,m-l/2)))
    face(a+b[::-1],c,lw=.03)
def tip(path,t=.55,size=6,c=ink,rev=False):
    i=max(1,min(len(path)-2,round(t*(len(path)-1))))
    d=unit(add(path[i+1],mul(path[i-1],-1)))
    if rev:d=mul(d,-1)
    n=-d[1],d[0]
    p=add(path[i],mul(d,.38*size))
    face([p,add(add(p,mul(d,-size)),mul(n,-size*.44)),add(p,mul(d,-size*.61)),add(add(p,mul(d,-size)),mul(n,size*.44))],c,lw=.2)
def stroke(a,b,width=1,c=ink,taper=0,rough=.1):
    flow([lerp(a,b,t) for t in span(0,1,16)],width,c,taper,rough)
def stipple(pt,r=.18,col=ink):
    C.setFillColor(color(col))
    C.circle(*pt,r,fill=1,stroke=0)
def hatch(a,b,w=.28):
    flow([lerp(a,b,t) for t in span(0,1,6)],w,ink,1,.038)
def curve(p0,p1,p2,p3,n=32):
    return [add(add(mul(p0,(1-t)**3),mul(p1,3*t*(1-t)**2)),add(mul(p2,3*t**2*(1-t)),mul(p3,t**3))) for t in span(0,1,n)]
def paired():
    """A polygonal path and its image under a univalent rational map."""
    import cmath
    new("paired",198,158)
    def circle(t):
        return cmath.exp(1j*t)
    g=Random(584)
    z=-.21-.18j
    path=[z]
    # Draw a fixed irregular path, ending on the marked arc.
    for q in [.13-.28j,.22-.04j,.095+.19j,.30+.32j,.47+.69j,circle(1.03)]:
        def bridge(z,w,h,n):
            if n==0:
                path.append(w)
                return
            mid=(z+w)/2+h*complex(g.gauss(0,1),g.gauss(0,1))
            if abs(mid)>.973: mid*=.963/abs(mid)
            bridge(z,mid,h*.69,n-1)
            bridge(mid,w,h*.69,n-1)
        bridge(path[-1],q,.107,7)
    def omega(z):
        return z/(1+.17j*z-.345*circle(-1.06)*z*z)
    for k in (0,1):
        def place(z):
            v=46+75j+35.5*z if k==0 else 143+74j+29*omega(z)
            return v.real,v.imag
        def p(t):return place(circle(t))
        for t in span(.09,2*pi+.025,123):
            if min(abs(t-2*pi*j/3) for j in range(4))<.095: continue
            a=p(t)
            v=unit(add(p(t+.003),mul(a,-1)))
            n=(v[1],-v[0])
            r=g.uniform(1.9,5.6)*(.74+.31*cos(2*t))
            hatch(add(a,mul(n,1)),add(add(a,mul(n,1+r)),mul(v,-1.7)),g.uniform(.24,.49))
        flow([p(t) for t in span(0,2*pi,400)],1.26)
        arc=[p(t) for t in span(0,2*pi/3,170)]
        flow(arc,1.66,wine)
        tip(arc,.73,5.65,wine)
        for t in (0,2*pi/3,4*pi/3):dot(p(t),1.79,ink)
        line([place(z) for z in path],ink,.62)
        dot(place(path[0]),2.36,ink)
        dot(place(path[-1]),2.48,wine,white)
    edge=curve((129,32),(110,13),(76,15),(60,31))
    flow(edge,1.06)
    tip(edge,.968,6.6)
    C.showPage()
    C.save()

paired()

# Brownian strip coordinates and the plane of exit probabilities.
def arm(p,q,col=ink,w=1.1,t=.65,size=5.8):
    g=[lerp(p,q,s) for s in span(0,1,80)]
    flow(g,w,col)
    tip(g,t,size,col)
def simplex():
    new("simplex",395,139)
    rng=Random(139)
    def S(u,v):return (25+72*u,63+9*u+47*v)
    for u in span(0,1,8)[1:]:
        if abs(u-.5)<.01:continue
        arm(S(u,-1.03),S(u,1.03),ink,1.53 if u==1 else .46,.75 if u<1 else .58,4.4 if u<1 else 5.8)
    arm(S(0,1.03),S(0,-1.03),ink,1.51,.27)
    for u,sign in [(0,-1),(1,1)]:
        for i in range(-23,25):
            p=S(u,i/24)
            hatch(add(p,(sign*.84,0)), add(p,(sign*rng.uniform(3.2,6.6),-2.8)),.42)
    for h in (.99,-.98,0):
        line([S(0,h),S(1,h)],gray,.53,[3,2.2])
    arm(S(.5,-1.03),S(.5,1.03),wine,1.65,.63,6.55)
    dot(S(.5,0),2.3,wine)
    dot(S(0,0),2.25,ink,ink)
    g=curve((115,64),(130,71),(158,71),(177,64))
    flow(g,1.0);tip(g,.956,7.27)
    o,x,y,z=(268,13),(357,46),(276,122),(187,33)
    for a in (x,y,z):
        line([o,a],gray,.72,[2.4,1.9])
    for a in (x,z):line([o,a],ink,.85)
    stroke(o,lerp(o,y,.237),.85)
    dot(o,1.33,ink,ink)
    def pt(u,v):return lerp(lerp(z,y,v),x,u)
    for u in span(0,1,8)[1:-1]:
        if abs(u-.5)>.01:arm(pt(u,0),pt(u,1),ink,.51,.73,3.98)
    for k in range(89):
        t=rng.random()
        a=lerp(z,x,t)
        p=lerp(a,y,rng.uniform(.025,.146))
        hatch(add(a,(0,.6)),p,rng.uniform(.24,.57))
    for k in range(570):
        u=rng.random()
        v=rng.random()**1.65
        stipple(pt(u,v),rng.uniform(.07,.24))
    for a,b in [(x,y),(y,z),(z,x)]:stroke(a,b,1.4)
    for p in (x,y,z):dot(p,1.96,ink,ink)
    arm(pt(.5,0),pt(.5,1),wine,1.83,.72,6.35)
    dot(pt(.5,.5),2.39,wine)
    C.showPage();C.save()

simplex()

# Fixed irregular lines illustrate stopped paths.
def trace(points,seed,m=4):
    rng=Random(seed)
    P=[points[0]]
    def chain(p,q,r,n):
        if n==0:
            P.append(q)
            return
        a=add(lerp(p,q,.5),(rng.gauss(0,r),rng.gauss(0,r)))
        chain(p,a,.685*r,n-1)
        chain(a,q,.685*r,n-1)
    for a,b in zip(points,points[1:]):chain(a,b,m,7)
    return P
def xy(o,r,t):return add(o,(r*cos(t),r*sin(t)))
def mathdist(p,q):return ((p[0]-q[0])**2+(p[1]-q[1])**2)**.5
def chords():
    new("chords",392,158)
    rng=Random(344)
    segs=[((26,116),(55,134),(65,144),(98,139)),((98,139),(117,134),(140,134),(156,117)),
         ((156,117),(186,92),(142,76),(161,47)),((161,47),(173,21),(123,29),(100,14)),
         ((100,14),(65,-1),(58,29),(27,29)),((27,29),(5,30),(6,60),(20,77)),
         ((20,77),(30,91),(1,99),(26,116))]
    for j,g in enumerate(segs):
        path=curve(*g,72)
        flow(path,1.9 if j<2 else 1.24,wine if j<2 else ink)
        for k in range(1,len(path)-2,3):
            p=path[k]
            d=unit(add(path[k+1],mul(p,-1)))
            n=(-d[1],d[0])
            hatch(add(p,mul(n,1.04)),add(add(p,mul(n,rng.uniform(3,6))),mul(d,-2.2)),.36)
    for p in [segs[0][0],segs[1][-1]]:dot(p,2,ink)
    pts=[(95,32),(76,62),(85,94),(70,107)]
    for p,q in zip(pts,pts[1:]):stroke(p,q,1.14)
    arm(pts[0],pts[1],ink,1.12,.53,6)
    x=(64,65);y=(97,82);r=mathdist(x,y)
    line([xy(x,r,t) for t in span(0,2*pi,180)],gray,.55,[2.5,1.8])
    P=trace([x,(52,73),(63,88),(72,79),(85,79),(89,85),y],56,2.3)
    for j,p in enumerate(P[:-1]):
        d=mathdist(p,x)
        if d>=r-.6:P[j]=lerp(x,p,(r-.63)/d)
    Q=trace([y,(119,86),(110,108),(125,119),(104,126),(98,139)],58,2.65)
    line(P,ink,.53);line(Q,ink,.53)
    arm(x,y,wine,1.72,.70,6.7)
    for q in (pts[0],pts[-1]):dot(q,1.85,ink)
    dot(x,2.41,ink);dot(y,2.55,wine);dot(Q[-1],2.42,wine)
    D=[(240,51),(293,19),(359,49),(344,112),(273,123),(240,51)]
    for i,(p,q) in enumerate(zip(D,D[1:])):
        arm(p,q,ink,1.22,[.69,.49,.33,.32,.50][i],6)
        d=unit(add(q,mul(p,-1)));n=-d[1],d[0]
        for j in range(24):
            u=(j+.6)/24
            a=lerp(p,q,u)
            hatch(add(a,mul(n,.55)),add(add(a,mul(n,rng.uniform(3.2,11))),mul(d,-3)),rng.uniform(.3,.55))
    for a,d in [((288,98),(-17,38)),((375,83),(-41,-7)),((239,72),(16,-36))]:
        end=add(a,mul(unit(d),r))
        arm(a,end,wine,1.55,.59,6.2)
        dot(a,1.83,ink)
        dot(end,2.18,wine)
    C.showPage();C.save()

chords()

def scales():
    new("scale",390,142)
    rng=Random(72)
    o=(76,69)
    for r in (30,60):
        pts=[xy(o,r,t) for t in span(0,2*pi,262)]
        flow(pts,1.08 if r<40 else 1.3,ink)
        for t in span(0,2*pi,96)[:-1]:
            if sin(t)>.38:continue
            hatch(xy(o,r+.78,t),xy(o,r+rng.uniform(1.7,5.3),t-.043),.36)
    s=xy(o,30,1.49);r=xy(o,60,-.12)
    def within(pts,rad):
        return [lerp(o,q,min(1,(rad-.8)/max(1e-6,mathdist(q,o)))) for q in pts[:-1]]+[pts[-1]]
    P=within(trace([o,(62,70),(70,81),(63,88),s],38,2.1),30)
    Q=within(trace([s,(90,102),(115,98),(103,93),(123,73),r],133,3),60)
    line(P,ink,.55);line(Q,ink,.55)
    for end in (s,r):
        arm(o,end,wine,1.2,.72,5.5)
        dot(end,2.17,wine)
    dot(o,1.85,ink,ink)
    # A strip of possible starting points, with the right normal drawn at the far end.
    p=(248,84);q=(354,84);step=(46,51)
    f=add(p,mul(step,-1));g=add(q,mul(step,-1))
    for j in range(500):
        t=rng.random()
        h=rng.random()
        stipple(lerp(lerp(f,g,t),lerp(p,q,t),h),rng.uniform(.09,.27),gray)
    for a,b in [(f,p),(g,q),(f,g)]: stroke(a,b,.72,ink)
    for j in range(25):
        a=lerp(f,g,j/25)
        hatch(a,add(a,(rng.uniform(1.3,9),rng.uniform(4.5,11))),rng.uniform(.3,.54))
    arm(p,q,ink,1.4,.28)
    arm(q,(354,44),ink,.89,.92)
    line([(343,84),(343,73),(354,73)],ink,.6)
    z=(294,84);a=add(z,mul(step,-.72));b=add(a,step)
    arm(a,b,wine,1.55,.47,6.6)
    for k in (a,b): dot(k,2.24,wine)
    dot(z,1.91,ink)
    # Dimension line between the crossing and the end of the step.
    a1=add(z,(-5.5,4.96))
    b1=add(b,(-5.5,4.96))
    line([a1,b1],gray,.62)
    for center in (a1,b1):
        line([add(center,(-1.85,1.67)),add(center,(1.85,-1.67))],gray,.65)
    for u in (0,.25,.5,.75,1):
        a=lerp(p,q,u)
        w=add(a,mul(step,-.48))
        if abs(a[0]-294)<19:continue
        arm(w,add(w,step),gray,.59,.79,4.6)
        dot(w,1.05,ink,ink)
    C.showPage();C.save()
scales()

def crosscuts():
    """The excluded order. Two constraints on the same Brownian path."""
    new("crosscuts",397,168)
    rng=Random(1701)
    left=[(96,18),(43,41),(24,75),(36,115),(96,151)]
    right=[(96,18),(141,42),(164,78),(147,117),(96,151)]
    def pieces(rim,ctl):
        return [curve(rim[i],a,b,rim[i+1],65) for i,(a,b) in enumerate(ctl)]
    a=pieces(left,[((71,24),(62,9)),((31,60),(19,49)),((29,94),(25,108)),((57,131),(62,157))])
    b=pieces(right,[((120,11),(126,25)),((149,51),(172,56)),((158,91),(172,112)),((129,120),(123,155))])
    for side,sign in ((a,-1),(b,1)):
        for path in side:
            flow(path,1.3)
            for i in range(0,64,3):
                x,y=path[i]
                d=unit(add(path[i+2],mul(path[i],-1)))
                normal=mul((d[1],-d[0]),sign)
                p=add((x,y),mul(normal,1))
                hatch(p,add(add(p,mul(normal,rng.uniform(1.0,6.1))),mul(d,rng.uniform(-4,-1))),rng.uniform(.24,.54))
    tip(a[2],.54,6.7,rev=True)
    tip(b[2],.45,6.7)
    for t in (left[0],left[4]):dot(t,1.88,ink,ink)
    def jagged(A,B,delta,n,simple=True):
        if n==0:return [A,B]
        m=lerp(A,B,.5)
        m=add(m,(0 if simple else rng.gauss(0,delta),rng.gauss(0,delta)))
        return jagged(A,m,delta*.61,n-1,simple)[:-1]+jagged(m,B,delta*.61,n-1,simple)
    def ridge(anchors,d=2.8):
        out=[anchors[0]]
        for x,y in zip(anchors, anchors[1:]):
            out+=jagged(x,y,d,6)[1:]
        return out
    bot=ridge([left[1],(61,44),(79,49),(118,42),right[1]])
    mid=ridge([left[2],(58,70),(93,79),(122,74),right[2]])
    top=ridge([left[3],(60,119),(88,113),(113,108),right[3]])
    for path,sign in [(top,-1),(bot,1)]:
        for i in range(0,len(path)-2,2):
            x,y=path[i]
            for j in range(1,6):
                stipple((x+rng.uniform(-.55,.55),y+sign*rng.uniform(1,12)),rng.uniform(.09,.3))
    for path,c in [(top,ink),(mid,wine),(bot,ink)]:
        line(path,c,1.25 if c==ink else 1.48)
        for t in (path[0],path[-1]):dot(t,2.1,c)
    dot((93,79),2.85,wine)
    # The arrow records a proposed order, not an actual strip map.
    link=curve((185,77),(195,83),(211,83),(227,77))
    flow(link,1.15);tip(link,.95,6.85)
    # Strip. Dotted lines project to the same horizontal interval I.
    lo,hi=259,381
    for x,s in [(lo,-1),(hi,1)]:
        stroke((x,15),(x,156),1.48)
        for j in range(17,154,3):
            hatch((x+s*.78,j),(x+s*rng.uniform(3,6.3),j-2.7),.46)
    for y,c in [(28,ink),(59,ink),(93,wine)]:
        for sign in (-1,1):
            t=y+sign*7.7
            line([(lo,t),(hi,t)],gray,.48,[2,2.5])
        path=ridge([(lo,y+1),(280,y-1),(309,y),(349,y+1),(hi,y-1)],1.5)
        line(path,c,1.19)
        for t in (path[0],path[-1]):dot(t,1.88,c)
    for x in (296,322):
        line([(x,69),(x,154)],gray,.75,[3.2,2])
    stroke((296,154),(322,154),.67)
    track=[(309,93)]
    for target in [(313,102),(304,118),(312,127),(310,136),(313,144)]:
        track+=jagged(track[-1],target,2.45,6,False)[1:]
    assert min(x for x,y in track)>296 and max(x for x,y in track)<322
    line(track,wine,.84)
    t=curve(track[-1],(313,145),(311,147),(311,151))
    flow(t,1.19,wine);tip(t,.86,6.65,wine)
    dot(track[0],2.65,wine)
    C.showPage()
    C.save()

crosscuts()


def circle_walk():
    """Two scales of stopping, with corresponding traces in the domain and strip.

    In normalized coordinates z = (w-s)/R the strip has |Re z| < 3/2.
    tan(pi*z/6) maps it to the disk. Rotate by -51 degrees and apply
    a -> a/(1-c*a-b*a*a), then scale and rotate for the left panel.
    The denominator has no zero on the closed disk since |c|+b<1.
    Two distinct points with the same image would have product -1/b.
    These formulas only supply a consistent drawing.
    """
    import cmath
    new("walk",432,125)
    rng=Random(1703)
    c=.214-.047j
    b=.775
    d=pi/180
    rot=cmath.exp(-51j*d)
    scale=94*cmath.exp(31j*d)
    angle=50*d
    def inv(z):
        a=rot*cmath.tan(pi*z/6)
        return scale*a/(1-c*a-b*a*a)
    def forward(w):
        a=w/scale
        q=2*a/(1+c*a+cmath.sqrt((1+c*a)**2+4*b*a*a))
        return 6/pi*cmath.atan(q/rot)
    def cis(t):return cmath.exp(1j*t)
    def place(z):return 65+z.real,50+z.imag
    def disk(z):return 228+48*z.real,60+48*z.imag
    Q=inv(cis(angle))
    rim=[inv(cis(t)) for t in span(0,2*pi,4096)]
    assert abs(c)+b<1 and max(abs(inv(forward(p))-p) for p in rim)<1e-8
    # Draw fine pen strokes just outside each rim, spaced by arclength.
    def edge(p,density=2.7):
        pts=[p(t) for t in span(0,2*pi,960)]
        run=0
        for a1,a2 in zip(pts,pts[1:]):
            run+=mathdist(a1,a2)
            if run<density:continue
            run-=density
            u=unit(add(a2,mul(a1,-1)))
            n=u[1],-u[0]
            m=max(0,-n[1]*.82-n[0]*.57)
            if m<.23:continue
            start=add(a1,mul(n,.82))
            end=add(add(start,mul(n,(.5+4*m)*rng.uniform(.62,1.30))),mul(u,-1.9))
            hatch(start,end,rng.uniform(.27,.53))
        flow(pts,1.18,ink,rough=.037)
    edge(lambda t:place(inv(cis(t))))
    edge(lambda t:disk(cis(t)))
    # Consecutive first contacts on circles of half the boundary distance.
    # Only the first five circles are shown. The broken tail ends at Q.
    def clearance(w):
        dt=2*pi/(len(rim)-1)
        j=min(range(len(rim)),key=lambda i: abs(rim[i]-w))
        lo,hi=(j-1)*dt,(j+1)*dt
        for _ in range(40):
            a,b=(lo*2+hi)/3,(lo+hi*2)/3
            if abs(w-inv(cis(a)))<abs(w-inv(cis(b))):
                hi=b
            else:
                lo=a
        return abs(w-inv(cis((lo+hi)/2)))
    chain=[0j]
    full=[]
    for j,offset in enumerate([55,-38,30,-25,19,-9,10,-12,7,5,-12,6,0]):
        w=chain[-1]
        radius=.5*clearance(w)
        v=w+radius*cis(cmath.phase(Q-w)+d*offset)
        chain.append(v)
        if j<5:
            x,y=place(w)
            C.setStrokeColor(color('#73717a'))
            C.setLineWidth(.52)
            C.circle(x,y,radius,fill=0,stroke=1)
        # One irregular polygonal trace, constrained to remain in each disk
        # until the sampled point. Its vertices are transported to the center.
        def bridge(z,t,h,n):
            if n==0:
                full.append(z)
                return
            m=(z+t)/2+h*complex(rng.gauss(0,1),rng.gauss(0,1))
            if abs(m-w)>.965*radius:
                m=w+.95*radius*(m-w)/abs(m-w)
            bridge(z,m,h*.69,n-1)
            bridge(m,t,h*.69,n-1)
        begin=len(full)
        bridge(w,v,.29*radius,6 if j<4 else 4)
        assert max(abs(p-w) for p in full[begin:])<radius and abs(abs(v-w)-radius)<1e-10
    full.append(Q)
    assert max(abs(forward(w)) for w in full[:-1])<1 and abs(forward(Q)-cis(angle))<1e-8
    line([place(z) for z in full],ink,.52)
    assert max(abs(inv(forward(z))-z) for z in full)<1e-8
    line([disk(forward(z)) for z in full],ink,.55)
    line([place(z) for z in chain[:6]],white,2.4)
    line([place(z) for z in chain[:6]],wine,1.25)
    line([place(z) for z in chain[5:]+[Q]],wine,1.17,[.25,2.36])
    for z in chain[:6]:dot(place(z),1.96 if z else 2.45,ink)
    dot(place(Q),2.95,wine)
    # Mark the direction of first contact in the image disk.
    a=curve((145,60),(153,63),(161,63),(169,60))
    flow(a,1);tip(a,.941,6.6)
    s,W=disk(0j),disk(cis(angle))
    line([s,disk(1)],gray,.54,[2.8,2.2])
    arc=[xy(s,16,t) for t in span(0,angle,48)]
    flow(arc,.66);tip(arc,.89,4.35)
    stroke(s,W,1.54,wine)
    dot(s,2.41,ink);dot(W,2.98,wine)
    # The third panel uses two thirds of the distance to the nearer wall.
    lo,hi=305,414
    for x,sign in ((lo,-1),(hi,1)):
        stroke((x,8),(x,117),1.35)
        for i in range(10,118,3):
            if sign==1 and abs(i-90)<8:continue
            hatch((x+sign*.9,i),(x+sign*rng.uniform(3.2,6.3),i-2.6),.42)
    start=(359.5,44)
    first=xy(start,(hi-lo)/3,angle)
    C.setLineWidth(.85)
    C.setStrokeColor(color(ink))
    C.circle(*start,(hi-lo)/3,fill=0,stroke=1)
    points=[first]
    for theta in [116,33,-65]:
        x,y=points[-1]
        r=2/3*min(x-lo,hi-x)
        if len(points)==1:
            line([xy((x,y),r,t) for t in span(0,2*pi,140)],'#747078',.46,[1.65,1.95])
        points.append(xy((x,y),r,theta*d))
    end=hi,points[-1][1]-5
    line(points,white,2.4)
    line(points,ink,1.04)
    line([points[-1],end],ink,1.12,[.15,1.95])
    for p in points[1:]:dot(p,1.83,ink)
    stroke(start,first,1.5,wine)
    dot(start,2.42,ink);dot(first,2.85,wine);dot(end,2.8,ink)
    C.showPage()
    C.save()

circle_walk()



def rank():
    """Three readings of the same mass on A, an interval, and the right wall."""
    new("rank",390,122)
    rng=Random(5195)
    z1,b,z2=(81,14),(113,51),(67,106)
    lo=curve(z1,(98,21),(111,32),b,100)
    hi=curve(b,(117,78),(95,104),z2,100)
    rim=[lo,hi,
        curve(z2,(42,108),(40,90),(27,80),85),
        curve((27,80),(14,70),(1,72),(10,44),86),
        curve((10,44),(20,13),(53,1),z1,120)]
    for j,path in enumerate(rim):
        run=0
        for p,q in zip(path,path[1:]):
            run+=mathdist(p,q)
            if run<2.6:continue
            run-=2.6
            d=unit(add(q,mul(p,-1)))
            n=(d[1],-d[0])
            m=max(0,-n[1]*.70-n[0]*.78)
            if j<2 and m<.15:continue
            hatch(add(p,mul(n,1)),add(add(p,mul(n,rng.uniform(2.6,4.3)*(1+.69*m))),mul(d,-2.9)),rng.uniform(.32,.54))
        flow(path,2.24 if j==0 else 1.25,wine if j==0 else ink)
    tip(lo,.39,6.6,wine)
    tip(hi,.62,5.6)
    for p in (z1,z2,(65,56),(314,36)):dot(p,2.37,ink)
    # Faint guides meet at the cumulative mass, neither a length nor an angle.
    scale,left,right=191,275,353
    for x,sign in [(left,-1),(right,1)]:
        for i in range(7,117,3):
            if sign>0 and min(abs(i-y) for y in (47,74,92))<5:continue
            hatch((x+sign*1.1,i),(x+sign*rng.uniform(3.2,6.4),i-2.95),.39)
        stroke((x,5),(x,117),1.25)
    arm((right,5),(right,74),wine,2.24,.34,6.9)
    arm((right,74),(right,117),ink,1.22,.72,5.6)
    stroke((scale,18),(scale,103),.92)
    stroke((scale,18),(scale,57),2.18,wine)
    for y in (18,103):stroke((scale-4,y),(scale+4,y),.96)
    for p,r,v in [(lo[62],37,47),(hi[32],79,92),(b,57,74)]:
        active=p==b
        t,u=(scale,r),(right,v)
        line([p,t,u],wine if active else gray,.75 if active else .52,[3,2.65] if active else [.9,2.5])
        for z in [p,t,u]:
            if active:dot(z,2.78,wine)
            else:dot(z,1.65,white,ink)
    C.showPage()
    C.save()

rank()
