# /// script
# requires-python = ">=3.12"
# dependencies = ["pypandoc-binary==1.17"]
# ///
"""Build a standalone pdfLaTeX submission source and referee PDF from the manuscript."""

import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import pypandoc

PAPERS = Path(__file__).resolve().parents[1] / "proofs"
PREAMBLE = r"""\documentclass[11pt,a4paper]{article}
\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage{lmodern,microtype,amsmath,amssymb,booktabs,longtable,array,calc}
\usepackage[top=2.2cm,bottom=2.35cm,left=2.65cm,right=2.65cm]{geometry}
\usepackage{xcolor}
\usepackage[unicode,pdfusetitle,colorlinks=true,urlcolor=blue!55!black,linkcolor=black]{hyperref}
\newcounter{none}
\makeatletter
\renewcommand{\maketitle}{\begin{center}{\LARGE\@title\par}\vspace{0.6em}
{\large\@author\par}\end{center}\vspace{0.25em}}
\makeatother
\setcounter{secnumdepth}{0}
\setlength{\parskip}{2pt plus 1pt}
\setlength{\emergencystretch}{1.5em}
\providecommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\ifdefined\pdfinfoomitdate\pdfinfoomitdate=1\fi
\ifdefined\pdftrailerid\pdftrailerid{}\fi
\ifdefined\pdfsuppressptexinfo\pdfsuppressptexinfo=15\fi
"""


def latex(markdown):
    return (
        pypandoc.convert_text(
            markdown,
            "latex",
            format="markdown",
            extra_args=["--wrap=none", "--shift-heading-level-by=-1"],
        )
        .replace("\r\n", "\n")
        .rstrip()
    )


def main():
    markdown = (PAPERS / "manuscript.md").read_text(encoding="utf-8")
    title, byline, sections = markdown.split("\n\n", 2)
    author = byline.strip().strip("*")
    body = latex(sections)
    body = body.replace(r"\section{Abstract}\label{abstract}", r"\begin{abstract}", 1)
    body = body.replace(
        r"\textbf{Keywords.}", "\\end{abstract}\n\n\\noindent\\textbf{Keywords.}", 1
    )
    tex = (
        PREAMBLE
        + "\n\\title{"
        + latex(title.removeprefix("# "))
        + "}\n\\author{"
        + latex(author)
        + "}\n\\date{}\n\\begin{document}\n\\maketitle\n"
        + body
        + "\n\\end{document}\n"
    )
    with TemporaryDirectory(prefix="zagreb-paper-") as folder:
        tmp = Path(folder)
        (tmp / "manuscript.tex").write_bytes(tex.encode("utf-8"))
        for _ in range(2):
            process = subprocess.run(
                [
                    "pdflatex",
                    "-interaction=nonstopmode",
                    "-halt-on-error",
                    "manuscript.tex",
                ],
                cwd=tmp,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                check=False,
            )
            if process.returncode:
                raise RuntimeError(process.stdout.decode(errors="replace")[-3000:])
        log = (tmp / "manuscript.log").read_text(encoding="utf-8", errors="replace")
        for line in log.splitlines():
            if "Overfull" in line or "undefined references" in line:
                print(line)
        for ext in ("tex", "pdf"):
            shutil.copyfile(tmp / f"manuscript.{ext}", PAPERS / f"manuscript.{ext}")
    print("Built proofs/manuscript.tex and proofs/manuscript.pdf.")


if __name__ == "__main__":
    main()
