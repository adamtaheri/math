"""Rebuild the three vector figures with ReportLab and DejaVu fonts.
The preprint compiles directly with the included figure PDFs.
"""
from pathlib import Path
from math import cos,sin,radians
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfbase.pdfdoc import PDFInfo, PDFDictionary, PDFString
from reportlab.lib.colors import HexColor

fontdir = Path('/usr/share/fonts/truetype/dejavu')
for n,f in [('BB','DejaVuSans-Bold'),('RR','DejaVuSerif'),('RB','DejaVuSerif-Bold')]:
    fm.registerFont(TTFont(n,str(fontdir/(f+'.ttf'))))
navy='#102f48'; teal='#00756d'; orange='#a33414'; steel='#486072'; paper='#ffffff'

class FigureInfo(PDFInfo):
    def format(self, document):
        return PDFDictionary({'Title':PDFString(self.title),'Producer':PDFString('ReportLab')}).format(document)

def text(x,y,s,font='RR',size=11,col=navy,align='left'):
    C.setFillColor(HexColor(col));C.setFont(font,size)
    (C.drawCentredString if align=='center' else C.drawRightString if align=='right' else C.drawString)(x,y,s)
def line(a,b,col=steel,w=.8):
    C.setStrokeColor(HexColor(col));C.setLineWidth(w);C.line(*a,*b)
def picture(P,E,special=(),poles=(),rim=(),rad=8):
    from itertools import combinations
    def det(a,b,d):
        x,y=P[a];u,v=P[b];r,s=P[d]
        return (u-x)*(s-y)-(v-y)*(r-x)
    for (a,b),(d,e) in combinations(E,2):
        if len({a,b,d,e})==4:
            assert not (det(a,b,d)*det(a,b,e)<0 and det(d,e,a)*det(d,e,b)<0),(a,b,d,e)
    for u,v in E:
        mark=(u,v)in special or (v,u)in special
        line(P[u],P[v],orange if mark else steel,1.8 if mark else 1)
    for v,(x,y) in P.items():
        color=orange if v in poles else teal if v in rim else navy
        C.setFillColor(HexColor(color if v in rim or v in poles else paper))
        C.setLineWidth(1);C.setStrokeColor(HexColor(color))
        C.circle(x,y,rad,fill=1,stroke=1)
        text(x,y-2.95,str(v),'BB',8.4,paper if v in rim or v in poles else color,'center')
def disk():
    pts={5:(-3,0),6:(-1,1.65),19:(0,1),20:(.23,0),16:(0,-1),11:(-1,-1.65),
         13:(-1.65,-.69),15:(-1.65,.69),17:(-.78,-.49),18:(-.78,.49),14:(-1.76,0),
         7:(2.5,1.65),9:(1.35,.73),12:(1.35,-.73),10:(2.5,-1.65),8:(4.2,0),
         21:(2.05,.79),22:(1.87,0),23:(2.05,-.79),24:(3.04,-.59),25:(3.04,.59),26:(2.51,0)}
    P={i:(273+56*x,pos-102+52*y) for i,(x,y)in pts.items()}
    E=[(5, 6), (5, 11), (5, 13), (5, 14), (5, 15), (6, 7), (6, 9), (6, 15), (6, 19), (7, 8), (7, 9), (7, 21), (7, 25), (8, 10), (8, 24), (8, 25), (9, 12), (9, 19), (9, 20), (9, 21), (9, 22), (10, 11), (10, 12), (10, 23), (10, 24), (11, 12), (11, 13), (11, 16), (12, 16), (12, 20), (12, 22), (12, 23), (13, 14), (13, 16), (13, 17), (14, 15), (14, 17), (14, 18), (15, 18), (15, 19), (16, 17), (16, 20), (17, 18), (17, 20), (18, 19), (18, 20), (19, 20), (21, 22), (21, 25), (21, 26), (22, 23), (22, 26), (23, 24), (23, 26), (24, 25), (24, 26), (25, 26)]
    L={5,6,11,*range(13,21)}
    picture(P,E,[(u,v) for u,v in E if (u in L)!=(v in L)],rim=[5,6,7,8,10,11],rad=9)

def connector():
    pts={'x':(0,2.45),'y':(0,-2.45),6:(-4,0),7:(-2.88,.185),8:(-1.84,.51),10:(-.9,.64),11:(-.97,-.66),5:(-2.36,-.51),
         35:(.22,-.23),36:(.82,.64),37:(2.85,.95),38:(2.85,-.95),40:(1.76,-.85),41:(.73,-.86)}
    P={i:(333+65*x,pos-87+30*y)for i,(x,y)in pts.items()}
    name=lambda i:{0:'x',1:'y'}.get(i,i)
    E=[(name(u),name(v))for u,v in [(0, 6), (0, 7), (0, 8), (0, 10), (0, 36), (0, 37), (1, 5), (1, 6), (1, 11), (1, 38), (1, 40), (1, 41), (5, 6), (5, 11), (6, 7), (7, 8), (8, 10), (10, 11), (10, 36), (11, 35), (11, 36), (11, 41), (35, 36), (35, 41), (36, 37), (37, 38), (38, 40), (40, 41)] if name(u) in P and name(v) in P]
    picture(P,E,[(10,36),(11,35),(11,36),(11,41)],['x','y'],[6,37,38],9)
    text(197,pos-91,'H','RB',12,teal,'center');text(446,pos-91,'H + 30','RB',11,teal,'center')

def shell():
    P={};E=[];S=[];R=[];Q=[]
    for i in range(3):
        p=str(i);a='a'+str(i);b='b'+str(i);n=str((i+1)%3);j='a'+n
        for k,u in enumerate((p,a,b)):
            t=radians(90-120*i-40*k)
            P[u]=(182+96*cos(t),pos-101+95*sin(t))
        E.extend([(p,a),(a,b),(b,n)]);S.extend([(b,j),(a,j)]);R.extend([a,b]);Q.append(p)
    picture(P,E+S,S,Q,R,10)
    x=422;y=pos-103
    pts={'i':(x-100,y),'k':(x+100,y),'s0':(x,y+24),'s1':(x,y-24),'a0':(x-50,y+76),'b0':(x+50,y+76),'a1':(x-50,y-76),'b1':(x+50,y-76)}
    edges=[('s0','s1')]
    for j in '01':
        edges.extend([('i','s'+j),('s'+j,'k'),('i','a'+j),('a'+j,'b'+j),('b'+j,'k')])
    picture(pts,edges,edges[:1],['i','k'],list(pts)[2:],10)
    for d in [1,-1]:text(x,y+50*d-4,'R','RB',12,teal,'center')


if __name__=='__main__':
    for filename,draw,box in [
        ('disk',disk,(92,0,426,204)),
        ('connector',connector,(60,0,470,174)),
        ('assembly',shell,(73,0,463,220))]:
        left,bottom,width,height=box
        C=Canvas(filename+'.pdf',pagesize=(width,height),invariant=1,initialFontName='BB')
        C._doc.info=FigureInfo()
        C.setTitle('Graph construction, '+filename)
        C.translate(-left,-bottom)
        pos=height+bottom-(8 if filename=='assembly' else 0)
        draw()
        C.showPage()
        C.save()
