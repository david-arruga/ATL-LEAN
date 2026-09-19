# Continuidad — tesis v0.30 y PDF completo (19/09/2026)

## Entrega documental

Se ha actualizado realmente MAIN_REVISADO.tex y generado un PDF completo de
136 páginas. No se entrega solo una nota. La revisión es v0.30, fechada el
19/09/2026; no se presenta como la tesis examinada en 2025 ni como una nueva
aprobación institucional. Se conservan los datos históricos de la portada.

Archivos de la conversación:
- TESIS_REVISADA_v030.pdf.
- MAIN_REVISADO_v030.tex (mismos bytes que MAIN_REVISADO.tex del paquete).
- TESIS_REVISION_v030_2026-09-19.zip, proyecto LaTeX con recursos e historial.

MAIN SHA-256:
cc27af5c9f3b1a6e39f18f87a84b8e885e74d356e67b5aac061ce68b01f9aa78
PDF SHA-256:
027966c32dacac8e5b10d030d64a8de1622f20b8c897c3dadfe5f9458eef5352

El MAIN/PDF y sus recursos NO se han subido a este repositorio ni a Overleaf.
Este checkpoint solo guarda identidad, alcance y continuidad. La entrega debe
recuperarse de los archivos de la conversación; no deducir una ruta de descarga
permanente a partir de su nombre. No es un clon de los repositorios de código.

## Base y conservación

Se consultó ESTADO_DOCUMENTAL_RECUPERADO.md. La base v0.29 se identifica por
contenido: MAIN de 304005 bytes, SHA-256
e70a4127f18b79167072c63f80928311b53be1a2232b384cccead91e30bfaa9b.
El paquete de recuperación contiene las revisiones v0.27–v0.29 pese a su
cabecera antigua; MAIN.tex y MAIN.diff siguen siendo históricos.

El paquete nuevo conserva las 90 rutas de la recuperación. Solo cuatro de
ellas cambian: MAIN_REVISADO.tex, refs.bib, CAMBIOS.md y AUDITORIA.md. Sus
originales están respaldados en HISTORICO_v029. Figuras, fuentes alternativas,
notas y registros de recuperación permanecen. Se entregan diffs exactos,
VERSION.json, REVISION_v030.md, manifiesto y logs. El estado documental actual
se distingue del antiguo estado recuperado, sin sobrescribir su historia.

## Cambios

El nuevo capítulo 5 documenta las etapas Lean, el contrato finito, la función
decideInputTimed, el certificado conjunto y el polinomio explícito en parámetros
de entrada. Distingue el contador abstracto de tiempo físico, el puente lógico
de coaliciones de la entrada ejecutable y la arena expandida de la reducida.
El corolario cúbico fija CGS y precios, no solo el número de agentes; tampoco
sustituye la cota lineal del compilador simbólico.

Se actualizan portada, resumen, objetivos, implementación y conclusión.
El capítulo 6 incorpora pruebas y mediciones Python previamente documentadas,
con su versión, protocolo y alcance. Las figuras históricas se conservan y
rotulan como tales. Se corrigen las conclusiones que pretendían inferir
linealidad universal, una cota por una curva o una comparación concluyente
con otros métodos. No se presentan esas figuras como reproducidas.
Se precisa en la introducción que la cota citada de satisfacibilidad ATL*
no se transfiere sin más al model checking de un CGS suministrado.

## Evidencia técnica reutilizada

Lean: código 1aa6f31bb55bdcdb6224fefbabd8c048b3fa73e8,
documentación 5e67579f45499e355c5bb9a3c947545ebaad1a81,
CI archivada 35389925770. Los cierres del contador y la decisión siguen vigentes.
Python: c4976e646a15616ad79f997f9ba4c63f6735a0d8,
rama codex/thesis-alignment; registros de tests, INDEXED_COMPILER,
INDEXED_SCALING e INDEXED_PROFILE. Sus 32 tests y mediciones son evidencia
archivada, no ejecuciones nuevas. Python sigue sin certificación formal.

## Comprobaciones efectivamente realizadas

Se reprodujo el fallo original de LaTeX en la línea 639 y se repararon displays,
agrupación, símbolos y maquetación sin cambiar las obligaciones matemáticas.
Se compiló el documento completo desde una carpeta sin auxiliares anteriores:
pdflatex, biber, pdflatex, pdflatex; las cuatro órdenes terminaron con código 0.
Resultado definitivo: 136 páginas. Último log sin errores, referencias/citas
indefinidas, overfull ni solicitud de repetir la compilación.

Se renderizaron las páginas y se inspeccionó su maquetación de conjunto, con
revisión detallada de las páginas nuevas y tablas. Se usaron MuPDF y Poppler
para las páginas clave. No se detectó contenido fuera del límite de página,
caracteres de sustitución ni marcadores «??». Los 37 enunciados y 26 entornos
de prueba anteriores siguen presentes tras normalizar espacios/comentarios:
es una comparación textual, NO una nueva auditoría matemática o del kernel.

Persisten nueve avisos h→ht de flotantes y un aviso Biber del ISBN heredado
0-262-62043-7 en Emerson1990; no se inventó una corrección bibliográfica.
Los logs, códigos de salida y VERIFICACION_v030.json se incluyen en la entrega.
No se ejecutaron Lean ni pruebas/benchmarks/experimentos Python nuevos.

## Pendientes y siguiente paso

La sincronización documental y el PDF íntegro quedan cerrados para v0.30.
La evaluación histórica/comparativa NO queda reproducida. Siguiente bloque:
fijar el protocolo de evaluación del Python indexado en una versión concreta,
con oráculos, semillas, datos brutos y tiempos de fases separados; ejecutar
las comprobaciones y trasladar después los resultados al MAIN/PDF y su versión.
No repetir las pruebas Lean cerradas ni confundir sus cotas con tiempo CPython.

Parser y generación de Listing, refinamiento de costes físicos, memoria,
certificación Python, nonemptiness y ATL* mantienen sus límites previos.
No se ha fusionado ni modificado main, borrado historia o publicado la tesis.
Este checkpoint y su enlace en README son cambios documentales con [skip ci],
no una nueva ejecución de Lean. Los algoritmos y lakefile permanecen intactos.
