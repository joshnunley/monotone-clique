"""Build the paper. Run with Python 3.11+, Pandoc 3 and a full TeX Live."""
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
import json, re, subprocess
from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

root = Path(__file__).resolve().parent
meta = json.loads((root.parent / "metadata/results.json").read_text())
title = meta["title"]
source = (root / "paper.md").read_text().strip()
assert source.startswith("# " + title)
source = source.replace("**Joshua Nunley** · Research preprint · 19 December 2026 · v0.1.0\n", "", 1)
def tex(text):
    return subprocess.check_output(
        ["pandoc", "-f", "markdown+tex_math_dollars-smart-implicit_figures",
         "-t", "latex", "--shift-heading-level-by=-1", "--wrap=none"], input=text, text=True).strip()

def typeset(md):
    blocks = []
    for para in md.strip().split("\n\n"):
        if para.startswith(("## 1. ", "## 2. ", "## 9. ", "## 15. ", "## References")):
            blocks.append(r"\clearpage" + "\n" + tex(para))
        elif para.startswith("| "):
            rows = [row.strip().strip('|').split(" | ") for row in para.splitlines()]
            n = len(rows[0])
            assert all(len(row)==n for row in rows if row is not rows[1])
            spec = 'l' + 'c'*(n-2) + r'>{\raggedright\arraybackslash}X'
            blocks.append(r"\begin{center}\small\begin{tabularx}{\linewidth}{@{}"+spec+r"@{}}\toprule")
            for i,row in enumerate(rows):
                if i == 1:
                    blocks.append(r"\midrule")
                    continue
                cells = [tex(cell.strip()) for cell in row]
                if i == 0:
                    cells = [r"\textbf{"+cell+"}" for cell in cells]
                blocks.append(" & ".join(cells)+r" \\")
            blocks.append(r"\bottomrule\end{tabularx}\end{center}")
        elif para.startswith("**Figure 2.**"):
            blocks.append(r"""\begin{center}
\begin{tikzpicture}[x=1.06cm,y=0.78cm,
 every node/.style={font=\small, text=ink},
 point/.style={circle,minimum size=0.25cm,fill=white,draw=ink,inner sep=1pt}]
\foreach \a/\b in {0/0,0/1,0/2,1/0,1/1,1/2,2/0,2/1,2/2} {
  \draw[ink!22] (0,\a)--(2.65,\b);
}
\draw[accent,line width=1.3pt] (0,1)--(2.65,0);
\foreach \a in {0,1,2} {
 \node[point] at (0,\a) {};
 \node[point] at (2.65,\a) {};
 \node[left] at (-.16,\a) {\a};
 \node[right] at (2.81,\a) {\a};
}
\fill[accent] (0,1) circle[radius=3pt];
\fill[accent] (2.65,0) circle[radius=3pt];
\node at (1.32,2.85) {one row};
\node[accent] at (1.32,-.74) {$z_{i,(1,0)}$};
\draw[ink!16] (4,-.9)--(4,3);
\foreach \y in {0,1,2} {
  \draw[accent,line width=1.2pt] (5,\y)--(8.18,\y);
  \node[point] at (5,\y) {};
  \node[point] at (8.18,\y) {};
}
\foreach \a/\b in {0/1,1/0,0/2,2/0,1/2,2/1}{
  \draw[ink!40,dotted,line width=.75pt] (5.12,\a)--(8.06,\b);
}
\node at (6.59,2.85) {one matching};
\node[accent] at (6.59,-.74) {three tests of flags};
\end{tikzpicture}
\end{center}""")
            blocks.append(r"\begingroup\small "+tex(para)+r"\par\endgroup")
        elif para.startswith("**Figure 1.**"):
            blocks.append(r"""\begin{center}
\begin{tikzpicture}[x=9cm,y=4.5cm,
 every node/.style={font=\small,text=ink}]
 \fill[accent!8] (0,0)--(0,.667)--(.333,.667)--(1,0)--cycle;
 \draw[ink!18] (.333,0)--(.333,.667);
 \draw[accent,line width=1.3pt] (0,.667)--(.333,.667)--(1,0);
 \draw[ink,->] (0,0)--(1.09,0);
 \draw[ink,->] (0,0)--(0,.83);
 \node[below] at (.333,0) {$1/3$};
 \node[below] at (1,0) {$1$};
 \node[below] at (0,0) {$0$};
 \node[left] at (0,.667) {$2/3$};
 \node[above] at (.64,.45) {$1-\gamma$};
 \node[above] at (.05,.81) {$\beta$};
 \node[right] at (1.09,0) {$\gamma$};
 \node at (.366,.242) {excluded};
\end{tikzpicture}
\end{center}""")
            blocks.append(r"\begingroup\small "+tex(para)+r"\par\endgroup")
        elif para.startswith("**AI disclosure.**"):
            blocks.append(r"\begin{disclosure}"+tex(para)+r"\end{disclosure}")
        elif para.startswith("**Abstract.**"):
            blocks.append(r"\begin{abstracttext}"+tex(para)+r"\end{abstracttext}")
        else:
            blocks.append(tex(para))
    return "\n\n".join(blocks)
preamble = r"""\documentclass[11pt,letterpaper]{article}
\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage[margin=1.10in,top=1.06in,bottom=1.09in]{geometry}
\usepackage{amsmath,amssymb,mathtools,mathpazo,booktabs,array,tabularx,tikz}
\usepackage[scaled=0.92]{helvet}
\usepackage{microtype,xcolor,titlesec,enumitem,hyperref}
\definecolor{ink}{HTML}{172C41}
\definecolor{accent}{HTML}{05665F}
\hypersetup{colorlinks=true,urlcolor=accent,linkcolor=ink,pdfauthor={Joshua Nunley},pdftitle={Monotone clique circuits, oracle wires and limited negations}}
\titleformat{\section}{\color{ink}\sffamily\bfseries\Large}{}{0pt}{}
\titleformat{\subsection}{\color{accent}\sffamily\bfseries\large}{}{0pt}{}
\titlespacing*{\section}{0pt}{14pt plus 2pt}{4pt}
\titlespacing*{\subsection}{0pt}{8pt plus 2pt}{3pt}
\setlist{leftmargin=1.6em,topsep=2pt,itemsep=1pt}
\setlength{\parskip}{5pt plus 1pt minus 1pt}
\setlength{\parindent}{0pt}
\setlength{\emergencystretch}{2.5em}
\renewcommand{\arraystretch}{1.15}
\newcommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{1pt}}
\newenvironment{disclosure}{\par\begingroup\color{accent}\footnotesize\sffamily}{\par\endgroup}
\newenvironment{abstracttext}{\par\begingroup\color{ink}\normalsize}{\par\endgroup}
\setcounter{secnumdepth}{0}
\pagestyle{plain}\raggedbottom
\linespread{1.07}\selectfont
\setlength{\footskip}{38pt}
\widowpenalty=9400\clubpenalty=9400
\begin{document}
{\raggedright\sffamily\bfseries\fontsize{24}{27}\selectfont\color{ink} TITLEHERE\par}
\vspace{3pt}
{\large Joshua Nunley}\quad{\small\color{accent}\sffamily 19 December 2026\quad / \quad v0.1.0}
\par\vspace{4pt}\hrule height .55pt\vspace{4pt}
"""
with TemporaryDirectory() as out:
    folder = Path(out)
    script = preamble.replace("Joshua Nunley",meta["author"]).replace("TITLEHERE",tex(title)) + typeset(source.split("\n",1)[1]) + "\n\\end{document}\n"
    (folder / "paper.tex").write_text(script)
    (root / "paper.tex").write_text(script)
    for _ in range(2):
        proc = subprocess.run(["pdflatex","-halt-on-error","-interaction=nonstopmode","paper.tex"],
                              cwd=out,text=True,stdout=subprocess.PIPE)
        if proc.returncode:
            print(proc.stdout[-1500:])
            raise SystemExit(proc.returncode)
    for msg in re.findall(r"Overfull[^\n]*\n[^\n]*", proc.stdout):
        print(msg)
    orig = PdfReader(folder / "paper.pdf")
    result = PdfWriter(clone_from=orig)
    result.add_metadata({"/Title": title, "/Author":meta["author"],
                         "/Subject":meta["summary"], "/Keywords":", ".join(meta["keywords"])})
    for page_num, page in enumerate(result.pages,1):
        w,h = float(page.mediabox.width), float(page.mediabox.height)
        stream = BytesIO()
        c = Canvas(stream, pagesize=(w,h), invariant=1)
        c.setFillColor(HexColor("#05665F"))
        c.rect(78,h-50,16,3,fill=1,stroke=0)
        c.setFont("Helvetica-Bold",8.1)
        c.drawString(102,h-51,meta["field"].upper())
        c.setFillColor(HexColor("#364D62"))
        c.setFont("Helvetica",8.1)
        c.drawRightString(w-78,h-51,"RESEARCH PREPRINT     /     AI DISCLOSURE ON PAGE 1")
        c.setStrokeColor(HexColor("#C4D1D5"))
        c.setLineWidth(.5)
        c.line(78,59,w-78,59)
        c.drawString(78,43,meta["short_title"])
        c.drawRightString(w-78,43,"VERSION 0.1.0")
        c.save()
        page.merge_page(PdfReader(stream).pages[0])
    result.write(root / "paper.pdf")
    print(title, len(result.pages), "pages")
    assert "AI disclosure" in PdfReader(root / "paper.pdf").pages[0].extract_text()
