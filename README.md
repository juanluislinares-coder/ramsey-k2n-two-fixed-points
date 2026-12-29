# Dos puntos fijos en coloraciones de Ramsey con dos órbitas abelianas
## Two fixed vertices in Ramsey colourings with two abelian orbits

[Juan Luis Linares Oyarzún](https://orcid.org/0009-0007-6510-8409) · 1.0.0 · 2026-12-29

[Zenodo · DOI 10.5281/zenodo.25771658](https://doi.org/10.5281/zenodo.25771658)

[Artículo en español](Articulo.pdf) · [English paper](Article.pdf) · [LaTeX ES](Articulo.tex) · [LaTeX EN](Article.tex)

### Resultado

Sea k > 1 impar. Un mismo grupo abeliano de orden 2k − 1 actúa por traslación en dos copias de sí mismo y fija otros dos vértices. Toda coloración de las aristas de K₄ₖ con dos colores que respete esa acción contiene un K₂,ₖ₊₁ monocromático. Basta la simetría. El equilibrio de filas se deduce en la prueba.

El teorema limita una familia de construcciones. No establece un valor de Ramsey ni trata grupos no abelianos. El [teorema de recuperación](Paridad.lean) permite identificar una función de signos en un grupo abeliano finito de orden impar a partir de su suma y de su cuadrado de convolución.

**Autoría y prioridad.** Nuestro equipo dedujo los teoremas que presentamos en esta nota. Al 29 de diciembre de 2026, no hemos podido constatar si otros autores ya los habían publicado. No reivindicamos prioridad.

### Result

Let k > 1 be odd. The same abelian group of order 2k − 1 acts by translation on two copies of itself and fixes two additional vertices. Every two-colouring of the edges of K₄ₖ invariant under this action contains a monochromatic K₂,ₖ₊₁. Symmetry suffices. Row balance follows in the proof.

The theorem restricts a family of constructions. It does not determine a Ramsey number or address nonabelian groups. The [recovery theorem](Paridad.lean) identifies a sign function on a finite abelian group of odd order from its sum and its convolution square.

**Authorship and priority.** Our team derived the theorems presented in this note. As of 29 December 2026, we have been unable to establish whether others have already published them. We make no claim of priority.

### Lean 4

[Registro de la verificación](VERIFICACION.txt). El enunciado principal es [TwoFixed.odd_k](DosFijos.lean). La función [common](Colores.lean) cuenta vértices distintos de ambos extremos. La existencia de al menos k+1 de ellos en un mismo color es exactamente la condición buscada. Los colores de la arista entre los dos extremos y de las aristas entre los vecinos elegidos son libres.

[Verification log](VERIFICACION.txt). The main statement is [TwoFixed.odd_k](DosFijos.lean). The function [common](Colores.lean) counts vertices distinct from both endpoints. Having at least k+1 such vertices in one colour is precisely the desired condition. The edge between the endpoints and the edges among the selected neighbours may have either colour.

| Archivo / File | Paso de la prueba / Proof step |
|---|---|
| [Paridad](Paridad.lean) | Recuperación por paridad · Recovery by parity |
| [Saturacion](Saturacion.lean) | Suma de autocorrelaciones y contradicción módulo 4 · Autocorrelation sum and contradiction modulo 4 |
| [Colores](Colores.lean) | Diagonal y recuento de vecinos · Diagonal and common-neighbour count |
| [Orbita](Orbita.lean) | Igualdad dentro de una órbita · Equality within an orbit |
| [Enlace](Enlace.lean) | Cota entre órbitas · Cross-orbit bound |
| [DosFijos](DosFijos.lean) | Acción y teorema · Action and theorem |
| [Limites](Limites.lean) | Ejemplos en cuatro y ocho vértices · Four- and eight-vertex examples |
| [Indice](Indice.lean) | Axiomas de 17 declaraciones · Axioms of 17 declarations |

Con Elan, Git y Bash, desde la raíz del paquete, ejecute los comandos siguientes. Se requiere conexión para preparar Mathlib por primera vez. Conserve el manifiesto y el archivo de versión.

With Elan, Git and Bash, run the following commands in the package root. The initial Mathlib setup requires network access. Keep the manifest and toolchain files.

```bash
lake exe cache get
bash verificar.sh
```

Si ya dispone de un proyecto con la misma revisión de Mathlib, puede indicar su ruta mediante `MATHLIB_PROYECTO`. El guion comprueba la versión, compila en una carpeta nueva y ejecuta `leanchecker` sobre cada módulo propio.

If you already have a project with the same Mathlib revision, set `MATHLIB_PROYECTO` to its path. The script checks the version, builds in a new directory and runs `leanchecker` on each local module.

### Ediciones / Editions

Con TeX Live, pdfLaTeX, TikZ, Latin Modern y Babel en ambos idiomas, ejecute dos veces cada orden. With TeX Live, pdfLaTeX, TikZ, Latin Modern and Babel for both languages, run each command twice.

```bash
pdflatex -halt-on-error Articulo.tex
pdflatex -halt-on-error Article.tex
```

### Licencias / Licenses

© 2026 Juan Luis Linares Oyarzún. Texto, figuras, PDF, fuentes TeX y documentación / text, figures, PDFs, TeX sources and documentation [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Código Lean, scripts y configuración / Lean code, scripts and configuration [Apache-2.0](LICENSE-Apache-2.0.txt). Las dependencias conservan sus licencias. Dependencies retain their own licenses.
