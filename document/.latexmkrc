# latexmk: compila formalismos.tex (pdflatex + bibtex).
# Os arquivos auxiliares ficam em build/; o PDF final é copiado para cá.
@default_files = ('formalismos.tex');
$pdf_mode = 1;
$out_dir = 'build';
$success_cmd = 'cp build/formalismos.pdf formalismos.pdf';
