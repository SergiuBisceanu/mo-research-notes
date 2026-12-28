"""Original vector artwork for the exit probability proof. Requires Python and ReportLab."""
from math import sin,cos,pi,atan,tan,log,exp
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab import rl_config

# Write compressed binary streams so that version control treats plates as PDFs.
rl_config.useA85 = 0

def color(a):
    return HexColor(a) if isinstance(a,str) else a
ink="#12121A"
gray="#515364"
wine="#991F37"
blue="#155694"
white="#FFFFFF"
steel="#9DA5B3"
pale="#E7EEF6"
rose="#FAE9EE"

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
# and draw points and open arrowheads in the coordinates of the surfaces.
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
        l=w*(.965+.059*sin(t*9+phase)+.024*cos(t*27-phase))*(1-.94*t**2 if taper==1 else (1-.92*(1-t)**2 if taper==-1 else 1))
        m=.28*rough*(.6*cos(24*t+phase)+.7*sin(13*t+phase)+.22*sin(59*t))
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
def curve(p0,p1,p2,p3,n=32):
    return [add(add(mul(p0,(1-t)**3),mul(p1,3*t*(1-t)**2)),add(mul(p2,3*t**2*(1-t)),mul(p3,t**3))) for t in span(0,1,n)]
def paired():
    """A polygonal path and its image under a univalent rational map."""
    import cmath
    new("paired",305,112)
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
        bridge(path[-1],q,.118,6)
    def omega(z):
        return z/(1+.18j*z-.388*circle(-1.06)*z*z)
    assert all(abs(q)<1 for q in path[:-1]) and abs(abs(path[-1])-1)<1e-10
    for k in (0,1):
        def place(z):
            v=64+58j+42*z if k==0 else 229+53j+34*omega(z)
            return v.real,v.imag
        def p(t):return place(circle(t))
        rim=[p(t) for t in span(0,2*pi,520)]
        flow(rim,1.02)
        arc=[p(t) for t in span(0,2*pi/3,170)]
        flow(arc,1.6,wine)
        tip(arc,.785,7,wine)
        for t in (0,2*pi/3,4*pi/3):dot(p(t),2.13,ink)
        line([place(z) for z in path],gray,.76)
        dot(place(path[0]),2.67,ink)
        dot(place(path[-1]),3.07,wine)
    edge=curve((173,55),(159,61),(139,61),(125,55))
    flow(edge,1.12)
    tip(edge,.95,7.1)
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
    def S(u,v):return (25+72*u,63+9*u+47*v)
    for h in (-1,1):
        line([S(0,h),S(1,h)],steel,.66,[3,2.2])
    line([S(0,0),S(1,0)],gray,.64,[3,2.2])
    arm(S(0,1.10),S(0,-1.10),ink,1.48,.29,6)
    arm(S(1,-1.10),S(1,1.10),ink,1.48,.70,6)
    for u in (.226,.774):
        arm(S(u,-1),S(u,1),gray,.7,.76,4.9)
    # Translate from height -h to zero. The highlighted portion of the
    # wall consists of precisely the exits changing arcs in the coupling.
    h=.55
    line([S(.5,-1.06),S(.5,1.06)],blue,.88)
    line([S(0,-h),S(.5,-h)],blue,.66,[2,2])
    line([S(0,0),S(0,-h)],blue,2.4)
    line([(21,63-47*h),(29,63-47*h)],blue,.91)
    arm(S(.5,-h),S(.5,0),blue,1.96,.6,6.8)
    dot(S(.5,-h),2.65,white,blue)
    dot(S(.5,0),2.98,blue)
    dot(S(0,0),2.38,ink)
    g=curve((119,62),(135,68),(155,68),(171,62))
    flow(g,1.04);tip(g,.96,7.05)
    o,x,y,z=(268,14),(357,46),(276,122),(187,33)
    for a in (x,z):line([o,a],gray,.88)
    stroke(o,lerp(o,y,.237),.88,gray)
    dot(o,1.6,ink,ink)
    def pt(u,v):return lerp(lerp(z,y,v),x,u)
    line([lerp(o,y,.237),y],steel,.75,[3,2.1])
    line([pt(0,.5),pt(1,.5)],gray,.64,[3,2.2])
    for u in (.226,.774):
        arm(pt(u,0),pt(u,1),gray,.72,.76,4.6)
    for a,b in [(x,y),(y,z),(z,x)]:stroke(a,b,1.28)
    for p in (x,y,z):dot(p,2.14,ink,ink)
    # The conditional fraction on the upper part of the left wall at u=1/2.
    # This formula and the quantile below are used solely to draw the plates.
    t=2*atan(exp(-pi*h))/pi
    line([pt(.5,0),pt(.5,1)],blue,.9)
    arm(pt(.5,t),pt(.5,.5),blue,1.98,.59,6.7)
    dot(pt(.5,t),2.65,white,blue)
    dot(pt(.5,.5),3.01,blue)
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
    for a,b in zip(points,points[1:]):chain(a,b,m,6)
    return P
def xy(o,r,t):return add(o,(r*cos(t),r*sin(t)))
def mathdist(p,q):return ((p[0]-q[0])**2+(p[1]-q[1])**2)**.5
def chords():
    new("chords",392,158)
    segs=[((22,116),(51,137),(65,143),(98,139)),((98,139),(117,136),(144,133),(156,117)),
         ((156,117),(186,92),(142,76),(161,47)),((161,47),(173,21),(123,29),(100,14)),
         ((100,14),(63,-2),(54,27),(22,28)),((22,28),(1,29),(3,58),(14,76)),
         ((14,76),(22,90),(-5,99),(22,116))]
    rim=[curve(*seg,78) for seg in segs]
    for j,path in enumerate(rim):
        flow(path,1.85 if j<2 else 1.1,wine if j<2 else ink)
    for p in [segs[0][0],segs[1][-1]]:dot(p,2,ink)
    pts=[(102,29),(77,54),(83,96),(61,115)]
    for p,q in zip(pts,pts[1:]):stroke(p,q,1.24)
    arm(pts[0],pts[1],ink,1.16,.62,6.52)
    x=(62,66);y=(102,76);r=mathdist(x,y)
    line([xy(x,r,t) for t in span(0,2*pi,180)],gray,.76,[3,2.4])
    P=trace([x,(42,72),(50,84),(41,91),(60,97),(70,88),(87,87),(94,83),y],74,2.27)
    for j,p in enumerate(P[:-1]):
        d=mathdist(p,x)
        if d>=r-.6:P[j]=lerp(x,p,(r-.63)/d)
    Q=trace([y,(119,86),(110,108),(125,119),(104,126),(98,139)],81,2.65)
    border=[p for arc in rim for p in arc]
    def interior(q):
        a,b=q
        return sum((y1>b)!=(y2>b) and a<x1+(b-y1)*(x2-x1)/(y2-y1)
                   for (x1,y1),(x2,y2) in zip(border,border[1:]))%2
    assert min(mathdist(p,x) for p in border)>r+1 and interior(x)
    assert max(mathdist(p,x) for p in P[:-1])<r
    assert all(interior(p) for p in Q[:-1]) and Q[-1]==border[78]
    line(P,gray,.72);line(Q,gray,.74)
    line([x,y],white,3.8)
    arm(x,y,wine,2.14,.216,6.62)
    # Mark the point where the retained step meets the middle edge of P.
    def cross(a,b):return a[0]*b[1]-a[1]*b[0]
    edge=add(pts[2],mul(pts[1],-1))
    ratio=cross(add(pts[1],mul(x,-1)),edge)/cross(add(y,mul(x,-1)),edge)
    z=lerp(x,y,ratio)
    assert .40<ratio<.50 and cross(add(y,mul(x,-1)),edge)>0
    dot(z,2.1,ink)
    n=unit((y[1]-x[1],x[0]-y[0]))
    line([add(z,mul(n,6.5)),add(y,mul(n,6.5))],blue,.8)
    for p in (z,y):line([add(p,mul(n,4.35)),add(p,mul(n,8.65))],blue,.79)
    for q in (pts[0],pts[-1]):dot(q,1.96,ink)
    dot(x,2.55,ink);dot(y,2.74,wine);dot(Q[-1],2.65,wine)
    D=[(232,46),(300,17),(359,49),(344,112),(266,116),(232,46)]
    for i,(p,q) in enumerate(zip(D,D[1:])):
        arm(p,q,ink,1.22,[.69,.49,.33,.32,.50][i],6)
    # Counterclockwise polygon. All three steps have length r.
    for a,d,loc in [((298,94),(-17,38),.27),((375,87),(-41,-7),.24),
                    ((236.1,66.1),(1,-3**.5),.45)]:
        end=add(a,mul(unit(d),r))
        arm(a,end,wine,1.98,loc,6.92)
        dot(a,2.04,ink)
        dot(end,2.35,wine)
    C.showPage();C.save()

chords()

def scales():
    new("scale",158,142)
    o=(76,69)
    for r in (60,30):
        pts=[xy(o,r,t) for t in span(0,2*pi,262)]
        flow(pts,1 if r<40 else 1.28,gray if r<40 else ink)
    s=xy(o,30,1.49);r=xy(o,60,-.12)
    def within(pts,rad):
        return [lerp(o,q,min(1,(rad-.8)/max(1e-6,mathdist(q,o)))) for q in pts[:-1]]+[pts[-1]]
    P=within(trace([o,(62,70),(70,81),(63,88),s],38,2.1),30)
    Q=within(trace([s,(90,102),(115,98),(103,93),(123,73),r],133,3),60)
    line(P,ink,.67);line(Q,ink,.67)
    for end,col in [(s,blue),(r,wine)]:
        arm(o,end,col,1.55,.68,5.8)
        dot(end,2.17,col)
    dot(o,1.85,ink,ink)
    C.showPage();C.save()
scales()

def crosscuts():
    """The forbidden order. Black cuts separate; a new path starts on the red cut."""
    new("crosscuts",400,155)

    # Smooth representatives keep the three cuts distinct from the wandering path.
    L=[(99,14),(33,44),(23,76),(42,114),(99,142)]
    R=[L[0],(161,40),(178,78),(162,114),L[-1]]
    def side(pts,controls):
        return [curve(a,c,d,b,60) for a,b,(c,d) in zip(pts,pts[1:],controls)]
    west=side(L,[((73,14),(53,18)),((27,52),(20,63)),
                 ((25,91),(37,103)),((57,137),(75,144))])
    east=side(R,[((124,15),(149,14)),((167,53),(179,66)),
                 ((177,94),(172,105)),((133,141),(121,141))])
    top=curve(L[3],(84,131),(118,97),R[3],100)
    low=curve(L[1],(75,26),(113,61),R[1],100)
    p=(86,72)
    middle=curve(L[2],(42,65),(66,68),p,60)+curve(p,(131,81),(132,90),R[2],76)[1:]
    face(top+east[2][::-1]+east[1][::-1]+low[::-1]+west[1]+west[2],"#E8EFF5")
    for wall in (west,east):
        for part in wall:flow(part,1.27)
    for cut in (top,low,middle):
        c=wine if cut is middle else ink
        flow(cut,2.1 if cut is middle else 1.53,c)
        for endpoint in (cut[0],cut[-1]):dot(endpoint,2.35,c)
    for end in (L[0],L[-1]):dot(end,2.17,ink)
    tip(west[2],.54,6.1,rev=True)
    tip(east[2],.46,6.1)
    # A finite portion of a path is shown in R. No shape is assumed for
    # the inverse image of the vertical tube.
    path=trace([p,(82,88),(99,95),(106,88),(119,95),(127,90),(143,93)],411,2.25)
    assert min(y for x,y in path)>60 and max(y for x,y in path)<105
    line(path,blue,1.04)
    dot(p,3.05,blue)
    dot(path[-1],1.85,blue)

    # In the hypothetical order both black bands lie below the red band.
    lo,hi=234,366
    marks=[]
    for y,c,offsets in ((24,ink,(2,-5,-3,1,6,-6,-2)),
                        (57,ink,(-1,4,5,0,-6,5,2)),
                        (91,wine,(1,-5,6,0,-6,6,-1))):
        face([(lo,y-8),(hi,y-8),(hi,y+8),(lo,y+8)],rose if c==wine else pale)
        a,b,d,e,f,g,h=offsets
        mid=(292,y+e)
        strand=curve((lo,y+a),(254,y+b),(268,y+d),mid,45)
        strand+=curve(mid,(320,y+f),(340,y+g),(hi,y+h),64)[1:]
        assert all(abs(q[1]-y)<8 for q in strand)
        flow(strand,2.0 if c==wine else 1.46,c)
        for endpoint in strand[0],strand[-1]:marks.append((endpoint,c))
    for x in (lo,hi):stroke((x,4),(x,151),1.29)
    for endpoint,c in marks:dot(endpoint,2.28,c)
    for x in (276,308):
        line([(x,101),(x,151)],blue,.61,[2.8,2.4])
    start=(292,91)
    path=trace([start,(286,103),(297,115),(285,126),(293,139)],211,1.93)
    assert min(x for x,y in path)>276 and max(x for x,y in path)<308
    line(path,blue,1.07)
    arrow=curve(path[-1],(295,142),(294,146),(294,151))
    flow(arrow,1.3,blue)
    tip(arrow,.83,7.15,blue)
    dot(start,3.05,blue)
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
    def edge(p):
        pts=[p(t) for t in span(0,2*pi,960)]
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
            C.setStrokeColor(color('#7C899B'))
            C.setLineWidth(.72)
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
    line([place(z) for z in full],ink,.6)
    assert max(abs(inv(forward(z))-z) for z in full)<1e-8
    line([disk(forward(z)) for z in full],ink,.63)
    line([place(z) for z in chain[:6]],white,2.4)
    line([place(z) for z in chain[:6]],wine,1.55)
    line([place(z) for z in chain[5:]+[Q]],wine,1.17,[.25,2.36])
    for z in chain[:6]:dot(place(z),1.96 if z else 2.45,ink)
    dot(place(Q),2.95,wine)
    # Mark the direction of first contact in the image disk.
    a=curve((145,60),(153,63),(161,63),(169,60))
    flow(a,1);tip(a,.941,6.6)
    s,W=disk(0j),disk(cis(angle))
    line([s,disk(1)],gray,.68,[2.8,2.2])
    arc=[xy(s,16,t) for t in span(0,angle,48)]
    flow(arc,.66);tip(arc,.89,4.35)
    stroke(s,W,1.8,wine)
    dot(s,2.41,ink);dot(W,2.98,wine)
    # The third panel uses two thirds of the distance to the nearer wall.
    lo,hi=305,414
    for x in (lo,hi):stroke((x,8),(x,117),1.33)
    start=(359.5,44)
    first=xy(start,(hi-lo)/3,angle)
    C.setLineWidth(1.11)
    C.setStrokeColor(color(ink))
    C.circle(*start,(hi-lo)/3,fill=0,stroke=1)
    points=[first]
    for theta in [116,33,-65]:
        x,y=points[-1]
        r=2/3*min(x-lo,hi-x)
        if len(points)==1:
            line([xy((x,y),r,t) for t in span(0,2*pi,140)],blue,.86,[2.85,1.97])
        points.append(xy((x,y),r,theta*d))
    end=hi,points[-1][1]-5
    line(points,white,2.4)
    line(points[1:],ink,1.04)
    line(points[:2],blue,1.45)
    line([points[-1],end],ink,1.12,[.15,1.95])
    for p in points[2:]:dot(p,1.92,ink)
    dot(points[1],2.45,blue)
    stroke(start,first,1.8,wine)
    dot(start,2.42,ink);dot(first,2.85,wine);dot(end,2.8,ink)
    C.showPage()
    C.save()

circle_walk()


def rank():
    """One pair of exits. The two highlighted boundary sets have equal mass."""
    import cmath
    new("rank",400,121)
    # The drawing uses a strip coordinate w with centre 1/2. Map the
    # strip to the disk, then deform it by a polynomial whose derivative
    # has positive real part throughout the disk. Only the artwork uses it.
    def deform(z):
        return z+(.08+.022j)*z*z+(.061-.095j)*z*z*z
    def domain(z):
        v=95+61j+50*deform(z)
        return v.real,v.imag
    def strip(w):
        return 247+104*w.real,55+104*w.imag
    def disk(w):return cmath.tan(pi*(w-.5)/2)
    def rim(t):return domain(cmath.exp(1j*t))
    cut=1+.184j
    hit=1-.247j
    start=.5+0j
    a,b=cmath.phase(disk(cut)),cmath.phase(disk(hit))
    assert -pi/2<b<a<pi/2 and abs(abs(disk(cut))-1)<1e-10
    assert abs(abs(disk(hit))-1)<1e-10
    arc=[rim(t) for t in span(-pi/2,a,210)]
    rest=[rim(t) for t in span(a,3*pi/2,360)]
    flow(rest,1.32)
    flow(arc,2.58,wine)
    tip(arc,.69,6.7,wine)
    for z in (-1j,1j):dot(domain(z),2.52,ink)
    dot(domain(disk(cut)),3.06,wine)
    wall=strip(cut)
    stroke((247,3),(247,118),1.28)
    stroke(wall,(351,118),1.29)
    arm((351,3),wall,wine,2.56,.677,6.98)
    dot(wall,3.07,wine)
    link=curve((175,58),(187,62.5),(208,62.5),(220,58))
    flow(link,1.02)
    tip(link,.942,6.8)

    # Both traces are drawn from the same vertices, with no intermediate
    # boundary contact. The two exits precede the marked points.
    stops=[start,.43-.081j,.515-.19j,.62-.106j,.748-.17j,.78-.292j,.93-.22j,hit]
    chain=trace([strip(w) for w in stops],728,2.65)
    def recover(p):return (complex(*p)-(247+55j))/104
    points=[recover(p) for p in chain]
    assert all(0<w.real<1 for w in points[:-1])
    assert abs(points[-1]-hit)<1e-8
    for view in (chain,[domain(disk(w)) for w in points]):
        line(view,blue,1.02)
        dot(view[0],2.65,ink)
        dot(view[-1],2.81,blue)
    C.showPage()
    C.save()

rank()
