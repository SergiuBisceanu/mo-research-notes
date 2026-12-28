"""Vector plates for the Brownian mapping note. Run with Python and ReportLab.

The traces are schematic. The maps used below to align the panels play no role
in the proof. All labels, including the map names, are typeset in paper.tex.
"""
import cmath
from math import sin, cos, pi, atan, exp, hypot
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab import rl_config

rl_config.useA85 = 0
ink = "#212429"
slate = "#51595F"
guide = "#8B9398"
crimson = "#991F37"
wash = "#F6E8EB"
light = "#EEF0F1"
white = "#FFFFFF"

def new(name,width,height):
    global C
    C = Canvas(name+".pdf",pagesize=(width,height),invariant=True,pageCompression=1)
    C.setCreator("Brownian geometry")
    C.setTitle(name)
    C.setLineCap(1)
    C.setLineJoin(1)

def finish():
    C.showPage()
    C.save()

def span(a,b,n=48):
    return [a+(b-a)*i/n for i in range(n+1)]

def pair(z):
    return z.real,z.imag

def mix(p,q,t):
    return (p[0]+t*(q[0]-p[0]), p[1]+t*(q[1]-p[1]))

def line(points,c=ink,width=1,dash=None,fill=None):
    C.saveState()
    C.setLineWidth(width)
    C.setStrokeColor(HexColor(c))
    if dash: C.setDash(dash)
    p=C.beginPath()
    p.moveTo(*points[0])
    for q in points[1:]: p.lineTo(*q)
    if fill:
        p.close()
        C.setFillColor(HexColor(fill))
    C.drawPath(p,stroke=bool(width),fill=bool(fill))
    C.restoreState()

def panel(points,c):
    line(points,width=0,fill=c)

def ring(p,r,c=ink,lw=1,fill=None,dash=None):
    C.saveState()
    C.setStrokeColor(HexColor(c))
    C.setLineWidth(lw)
    if fill: C.setFillColor(HexColor(fill))
    if dash: C.setDash(dash)
    C.circle(*p,r,stroke=bool(lw),fill=bool(fill))
    C.restoreState()

def dot(p,r=2.1,c=ink):
    ring(p,r,c=white,lw=.55,fill=c)

def open_dot(p,r=2.4,c=ink):
    ring(p,r,c=c,lw=1,fill=white)

def tip(p,q,c=ink,size=5.8):
    # A narrow, filled arrowhead. The tip is at q.
    d=complex(*q)-complex(*p)
    d=size*d/abs(d)
    z=complex(*q)
    panel([q,pair(z-d*(1+.38j)),pair(z-.78*d),pair(z-d*(1-.38j))],c)

def arrow(a,b,c=ink,lw=1,t=.6,size=6):
    line([a,b],c,lw)
    tip(a,mix(a,b,t),c,size)

def link(a,b):
    line([a,mix(a,b,.965)],ink,.88)
    tip(a,b,ink,6.6)

def bez(p,*segments,n=28):
    """Sample successive cubics through deliberately chosen control points."""
    pts=[p]
    for b,c,d in segments:
        a=pts[-1]
        for t in span(0,1,n)[1:]:
            r=1-t
            pts.append(tuple(a[j]*r**3+3*b[j]*t*r**2+3*c[j]*r*t**2+d[j]*t**3
                             for j in (0,1)))
    return pts

def paired():
    """A single trace, shown first in the Jordan domain and then in the disk."""
    new("paired",305,112)
    def disk(z):return pair(235+55j+42*z)
    def domain(z):
        return pair(65+54j+39*z/(1+.11j*z-.296*cmath.exp(-.94j)*z*z))
    stop=cmath.exp(1.02j)
    path=bez((-.35,-.24),
             ((-.32,.02),(.12,-.29),(.08,-.01)),
             ((.02,.34),(.39,.11),(.34,.40)),
             ((.31,.59),(.52,.61),pair(stop)))
    assert all(abs(complex(*p))<1 for p in path[:-1])
    for place in [domain,disk]:
        def rim(t):return place(cmath.exp(1j*t))
        line([rim(t) for t in span(2*pi/3,2*pi,280)],ink,1.02)
        line([rim(t) for t in span(0,2*pi/3,140)],crimson,2.38)
        for t in (0,2*pi/3,4*pi/3):dot(rim(t),2.13)
        trace=[place(complex(*p)) for p in path]
        line(trace,ink,.91)
        dot(trace[0],2.65)
        open_dot(trace[-1],2.53)
    link((135,55),(181,55))
    finish()

def simplex():
    """A vertical displacement is parallel to the opposite edge of the simplex."""
    new("simplex",395,134)
    # First probability u=1/2. For the drawing only, use the conditional
    # probability at height -h to align both pairs of points exactly.
    h=.40
    t=2*atan(exp(-pi*h))/pi
    dy=54*(.5-t)
    strip_start=67-68*h
    # Strip, shown with horizontal sides open.
    for x in (43,111):line([(x,13),(x,121)],ink,1.08)
    line([(43,67),(77,67)],guide,.69,[2,2.7])
    line([(43,strip_start),(77,strip_start)],guide,.69,[2,2.7])
    line([(43,strip_start),(43,67)],crimson,2.75)
    for y in (67,strip_start): line([(39.9,y),(46.1,y)],ink,.91)
    link((148,67),(200,67))
    # In probability coordinates the side opposite e1 is also vertical.
    e2,e3,e1=(239,121),(239,13),(341,67)
    line([e1,e2,e3,e1],ink,1.05,fill="#F7F6F6")
    for p in (e1,e2,e3):dot(p,2.05)
    for x,extent,y0 in ((77,54,strip_start),(290,27,67-dy)):
        line([(x,67-extent),(x,67+extent)],slate,.77,[2.1,2.7])
        arrow((x,y0),(x,67),crimson,1.65,.71,6.05)
        open_dot((x,y0),2.46,crimson)
        dot((x,67),2.89,crimson)
    finish()

def chords():
    """Keep the one-step experiment distinct from cancellation on a closed curve."""
    new("chords",392,158)
    top=(110,137)
    a=(34,120)
    b=(153,116)
    arc=bez(a,((58,136),(86,142),top),((130,134),(144,127),b))
    rim=bez(b,((169,97),(165,78),(155,62)),
            ((128,17),(90,4),(53,18)),
            ((10,34),(-3,95),a))
    line(rim,ink,1.03)
    line(arc,crimson,2.22)
    for p in (a,b):dot(p)
    # Tilt the edge very slightly so that its orientation is unambiguous.
    x,Y=(64,73),(110,73)
    r=46
    bottom,upper=(80,25),(94,121)
    z=mix(bottom,upper,(x[1]-bottom[1])/(upper[1]-bottom[1]))
    assert min(hypot(p[0]-x[0],p[1]-x[1]) for p in arc+rim)>r+1
    assert x[0]<z[0]<Y[0]
    ring(x,r,guide,.77,dash=[3,2.75])
    arrow(bottom,upper,ink,1.17,.82,6.8)
    for p in (bottom,upper):dot(p,1.94)
    # Only the straight step is counted. The curve from Y to X is the continuation.
    path=bez(Y,((128,85),(105,96),(120,107)),((136,119),(109,123),top))
    def inside(p,polygon):
        px,py=p
        return sum((y1>py)!=(y2>py) and px<x1+(py-y1)*(x2-x1)/(y2-y1)
                   for (x1,y1),(x2,y2) in zip(polygon,polygon[1:]))%2
    assert inside(x,arc+rim) and all(inside(p,arc+rim) for p in path[:-1])
    line(path,slate,.91)
    arrow(x,Y,crimson,1.84,.39,6.5)
    dot(x,2.55)
    dot(z,2.15)
    open_dot(Y,2.55,crimson)
    open_dot(top,2.48)
    # Positive orientation. The third step cuts off one vertex.
    D=[(230,81),(258,32),(333,32),(361,81),(333,130),(258,130),(230,81)]
    line(D,ink,1.06,fill=light)
    arrow(D[1],D[2],ink,1.06,.54,6.6)
    steps=[((286,107),(286,153),1,.80),
           ((376,96),(330,96),-1,.78),
           ((238.5,104),(238.5,58),0,.57)]
    for start,end,score,position in steps:
        assert abs(hypot(start[0]-end[0],start[1]-end[1])-r)<1e-8
        assert inside(start,D)-inside(end,D)==score
        if score==0:assert inside(mix(start,end,.5),D)
        arrow(start,end,crimson,1.72,position,6.74)
        dot(start,2.04)
        open_dot(end,2.19,crimson)
    finish()

def scales():
    """A pair of first directions at a common centre."""
    new("scale",158,142)
    centre=76+69j
    z=pair(centre)
    ring(z,59,ink,1.02)
    ring(z,31,ink,.87,wash)
    for radius,theta in ((31,2.10),(59,.23)):
        q=pair(centre+radius*cmath.exp(1j*theta))
        arrow(z,q,crimson,1.48,.68,5.75)
        open_dot(q,2.21,crimson)
    dot(z,2.55)
    finish()

def crosscuts():
    """The middle cut cannot map into the top band. Both panels are schematic."""
    new("crosscuts",400,155)
    centre=99+77j
    def rim(t):return pair(centre+75*cos(t)+64j*sin(t))
    angle=.58
    a,b=angle,pi-angle
    top=bez(rim(b),((77,105),(120,105),rim(a)))
    low=bez(rim(-b),((77,49),(120,49),rim(-a)))
    west=[rim(t) for t in span(b,2*pi-b,95)]
    east=[rim(t) for t in span(-a,a,95)]
    panel(top+east[::-1]+low[::-1]+west[::-1],light)
    line([rim(t) for t in span(0,2*pi,360)],ink,1)
    for cut in (top,low):line(cut,ink,1.14)
    line([rim(pi),rim(0)],crimson,2.1)
    for t in (pi/2,-pi/2):dot(rim(t),2.1)
    for t in (pi,0):dot(rim(t),2.4,crimson)
    p=(84,77)
    trace=bez(p,((82,88),(95,97),(105,91)),((117,84),(124,94),(133,96)))
    assert all(70<y<104 for x,y in trace)
    line(trace,ink,1.02)
    tip(trace[-5],trace[-1],ink,5.9)
    open_dot(p,2.7)

    left,right=237,365
    for y,c in [(24,ink),(57,ink),(90,crimson)]:
        panel([(left,y-7),(right,y-7),(right,y+7),(left,y+7)],wash if c==crimson else light)
        line([(left,y),(right,y)],c,1.98 if c==crimson else 1.1)
    for x in (left,right):
        line([(x,4),(x,150)],ink,1.06)
        dot((x,90),2.4,crimson)
    for x in (283,319):line([(x,98),(x,150)],guide,.67,[3,2.8])
    start=(301,90)
    path=bez(start,((302,103),(285,107),(299,117)),((314,127),(301,133),(301,149)))
    assert all(283<x<319 for x,y in path)
    line(path,ink,1.08)
    tip(path[-4],path[-1],ink,6.45)
    open_dot(start,2.7)
    finish()

def circle_walk():
    """Two scales of stopping. Only the successive contacts and chords are shown.

    In normalized coordinates z = (w-s)/R the strip has |Re z| < 3/2.
    tan(pi*z/6) maps it to the disk. Rotate by -51 degrees and apply
    a -> a/(1-c*a-b*a*a), then scale and rotate for the left panel.
    The denominator has no zero on the closed disk since |c|+b<1.
    Two distinct points with the same image would have product -1/b.
    These formulas only supply a consistent drawing.
    """
    new("walk",432,125)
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
        line(pts,ink,1.02)
    edge(lambda t:place(inv(cis(t))))
    edge(lambda t:disk(cis(t)))
    # Consecutive first contacts on circles of half the boundary distance.
    # Show the first three circles. The dotted tail indicates convergence to Q.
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
    for j,offset in enumerate([-24,23,-15,11,-6,3,-4,2,1,-1,0,0]):
        w=chain[-1]
        radius=.5*clearance(w)
        v=w+radius*cis(cmath.phase(Q-w)+d*offset)
        chain.append(v)
        assert abs(abs(v-w)-radius)<1e-10
        if j<3:ring(place(w),radius,guide,.81)
    assert max(abs(forward(w)) for w in chain)<1
    assert abs(forward(Q)-cis(angle))<1e-8
    line([place(z) for z in chain[:4]],crimson,1.58)
    line([place(z) for z in chain[3:]+[Q]],crimson,1.52,[.33,2.88])
    for z in chain[:4]:dot(place(z),2.1 if z else 2.45,ink)
    dot(place(Q),2.85,crimson)

    link((145,60),(166,60))
    s,W=disk(0j),disk(cis(angle))
    cap=[s]+[pair(complex(*s)+18*cis(t)) for t in span(0,angle)]
    panel(cap,wash)
    line(cap[1:],ink,.76)
    line([s,disk(1)],slate,.73,[2.8,2.35])
    line([s,W],crimson,1.94)
    dot(s,2.48);dot(W,2.87,crimson)

    lo,hi=305,414
    for x in (lo,hi):line([(x,6),(x,118)],ink,1.07)
    start=(359.5,44)
    radius=(hi-lo)/3
    first=pair(complex(*start)+radius*cis(angle))
    r=2*(hi-first[0])/3
    second=pair(complex(*first)+r*cis(113*d))
    ring(start,radius,ink,1.03)
    ring(first,r,crimson,.99,dash=[3,2.35])
    line([start,first],crimson,1.94)
    line([first,second],ink,1.02)
    dot(start,2.45)
    dot(first,2.84,crimson)
    dot(second,2.1)
    finish()

def rank():
    """One pair of exits. The two highlighted boundary sets have equal mass."""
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
    line(rest,ink,1.04)
    line(arc,crimson,2.47)
    for z in (-1j,1j):dot(domain(z),2.28)
    dot(domain(disk(cut)),2.84,crimson)
    wall=strip(cut)
    line([(247,3),(247,118)],ink,1.04)
    line([wall,(351,118)],ink,1.04)
    line([(351,3),wall],crimson,2.47)
    dot(wall,2.84,crimson)
    link((175,58),(220,58))
    # Smooth schematic trace in the strip and its pointwise image in the domain.
    chain=bez(strip(start),((302,33),(319,60),(324,39)),((328,25),(340,39),strip(hit)))
    points=[(complex(*p)-(247+55j))/104 for p in chain]
    assert all(0<w.real<1 for w in points[:-1])
    assert abs(points[-1]-hit)<1e-8
    for view in (chain,[domain(disk(w)) for w in points]):
        line(view,ink,.96)
        dot(view[0],2.65)
        open_dot(view[-1],2.73)
    finish()

if __name__=="__main__":
    paired()
    simplex()
    chords()
    scales()
    circle_walk()
    crosscuts()
    rank()
