"""Build the manuscript. The source is UTF-8 with one paragraph per line."""
from pathlib import Path
from importlib.util import find_spec
from html import escape
import re
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfbase import pdfmetrics as pm
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph,Table,TableStyle
from reportlab.lib.pagesizes import A4
base=Path(__file__).parent
fonts=Path(find_spec('matplotlib').origin).parent/'mpl-data'/'fonts'/'ttf'
for name,fn in [('Serif','DejaVuSerif'),('Heavy','DejaVuSerif-Bold'),('Sans','DejaVuSans'),
                ('Bold','DejaVuSans-Bold')]:
    pm.registerFont(TTFont(name,str(fonts/(fn+'.ttf'))))
pm.registerFontFamily('Serif',normal='Serif',bold='Heavy')
navy='#102d42'
teal='#006b65'
ink='#1e303a'
muted='#4e6371'
wash='#ecf5f3'
W,H=A4
x=50
width=W-2*x
src=(base/'paper.txt').read_text(encoding='utf8').strip().split('\n---\n')
c=Canvas(str(base/'paper.pdf'),pagesize=A4,invariant=1)
c.setTitle('How Many Updates Can a Softmax Reader Search?')
c.setAuthor('')
c.setCreator('ReportLab')
c.setSubject('Adaptive retrieval under coordinatewise error')

def fmt(t):
    s=escape(t)
    s=re.sub(r'\*\*(.*?)\*\*',r'<b>\1</b>',s)
    s=re.sub(r'\^\{(.*?)\}',r'<super>\1</super>',s)
    s=re.sub(r'_\{(.*?)\}',r'<sub>\1</sub>',s)
    return s

def para(t,font,size,color,leading=1.38,align=0):
    return Paragraph(fmt(t),ParagraphStyle('p',fontName=font,fontSize=size,
        leading=size*leading,textColor=HexColor(color),alignment=align,splitLongWords=0))

def show(page,num,scale,actual):
    y=H-64
    lines=page.splitlines()
    for line in lines:
        if not line:continue
        pre=0
        post=10
        dx=0
        if line.startswith('# '):
            item=para(line[2:],'Bold',22*scale,navy,1.14)
            post=14
        elif line.startswith('## '):
            item=para(line[3:],'Bold',12*scale,teal,1.24)
            pre=6
            post=5
        elif line.startswith('> '):
            item=para(line[2:],'Sans',10.7*scale,navy,1.38)
            pre=7
            post=15
            dx=12
        elif line.startswith('= '):
            item=para(line[2:],'Serif',10.9*scale,teal,1.5,1)
            post=10
        elif line.startswith('~ '):
            item=para(line[2:],'Sans',9.6*scale,muted,1.34)
            post=6
        elif line.startswith('|'):
            rows=[r.split('|') for r in line[1:].split(' // ')]
            sizes=list(map(float,rows.pop(0)))
            grid=[[para(t,'Bold' if not i else 'Sans',9.1*scale,'#ffffff' if not i else navy,1.25)
                   for t in r] for i,r in enumerate(rows)]
            item=Table(grid,colWidths=[width*w/sum(sizes) for w in sizes])
            item.setStyle(TableStyle([('BACKGROUND',(0,0),(-1,0),HexColor(navy)),
                ('ROWBACKGROUNDS',(0,1),(-1,-1),[HexColor(wash),HexColor('#f7f9fa')]),
                ('VALIGN',(0,0),(-1,-1),'MIDDLE'),('TOPPADDING',(0,0),(-1,-1),5),
                ('BOTTOMPADDING',(0,0),(-1,-1),5)]))
            post=12
        else:
            item=para(line,'Serif',10.4*scale,ink,1.425)
        _,h=item.wrap(width-2*dx,H)
        y-=pre+h
        if actual:
            if dx:
                c.setFillColor(HexColor(wash))
                c.rect(x,y-6,width,h+13,fill=1,stroke=0)
                c.setFillColor(HexColor(teal))
                c.rect(x,y-6,2.5,h+13,fill=1,stroke=0)
            item.drawOn(c,x+dx,y)
        y-=post
    return y

for i,page in enumerate(src,1):
    c.setFillColor(HexColor(teal))
    c.setFont('Bold',8)
    c.drawString(x,H-36,'SOFTMAX RETRIEVAL     /     RESEARCH ARTICLE')
    c.setFillColor(HexColor(muted))
    c.drawRightString(W-x,H-36,'DECEMBER 2026')
    c.setStrokeColor(HexColor('#aac9c6'))
    c.line(x,H-46,W-x,H-46)
    c.line(x,44,W-x,44)
    c.setFont('Sans',8)
    c.drawString(x,29,'How Many Updates Can a Softmax Reader Search?')
    c.drawRightString(W-x,29,f'{i:02}    /    {len(src):02}')
    scale=1.095
    while show(page,i,scale,False)<46 and scale>.84:
        scale=round(scale-.005,3)
    y=show(page,i,scale,True)
    print(i,scale,round(y))
    if y<46: raise ValueError(f'Page {i} overflows')
    c.showPage()
c.save()
