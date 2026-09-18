# Continuidad ATL→ACG — certificado instrumentado (18/09/2026)

## Identidad y resultado

Repositorio: `david-arruga/ATL-LEAN`. Rama: `codex/lean-baseline`.
Base: `119feb8b234b593e6c9c79eca1b93ce49540da65`.
Código corregido y compilado: `e7f1c451efde191f49f34735915960f42801c0fe`.
Archivo: `ACGFiniteATLDecisionCertificate.lean`, en la raíz.
CI del código: ejecución `35326922544`, trabajo `105542005283`.
Resultado consultado: `completed / success`, finalizado el 18/09/2026 a las
09:02:06 UTC. El bloqueo de indexación de este certificado queda cerrado.

## Cambio exacto

Se mueve el corchete de apertura de indexación junto al término del vector,
en los dos enunciados del certificado. El espacio/salto de línea anterior
hacía interpretar el corchete como un argumento de lista aplicado al vector.
No cambian los cuerpos de prueba, las hipótesis, la cota ni el programa solver.
El diff del commit contiene únicamente esos dos cambios de disposición.
No se rehace ni se presenta como nueva la demostración lógica preexistente.

## Comprobaciones efectivamente realizadas

GitHub Actions ejecutó el `lake build` configurado con Lean 4.33.1 y las
versiones de dependencias del repositorio. El registro contiene:

```text
Built ACGFiniteATLDecisionCertificate (1.2s)
Build completed successfully (856 jobs).
```

Las dos órdenes `#print axioms` del módulo recién compilado dieron estas
dependencias, sin `sorryAx` ni axiomas específicos añadidos por el proyecto:

| Teorema en ACGFiniteATLDecisionCertificate | Dependencias impresas |
|---|---|
| `atl_solveMaskTimed_iff_models` | `propext`, `Classical.choice`, `Quot.sound` |
| `atl_timed_solver_certificate` | `propext`, `Classical.choice`, `Quot.sound` |

También se compiló `ACGFiniteATLSolverCost`; su teorema
`solveMaskTimed_atl_bound` imprimió esas mismas tres dependencias.
La comprobación local de integridad reprodujo los identificadores Git de los
bytes originales y corregidos. Eso comprueba el parche, no sustituye a Lean.

Límites de esta validación: fue un build ordinario con cachés, no una
recompilación limpia de cada archivo existente. Hubo advertencias históricas
en otros módulos. No se ejecutaron `lake test`, `lake lint`, `mk_all-check`,
los verificadores externos ni la acción independiente `axiom-audit`.
La lectura de las dos salidas `#print axioms` sí se realizó; no se declara
una auditoría independiente de todo el repositorio. Docgen quedó omitido.

## Alcance que debe conservarse

`atl_solveMaskTimed_iff_models`: el bit inicial del solver instrumentado
es verdadero si y solo si `models C C.s0 f`, con los tipos, enumeraciones
finitas y correspondencia de etiquetado booleano del enunciado.

`atl_timed_solver_certificate`: reúne esa equivalencia y la cota del contador
para la misma llamada `solveMaskTimed` y los mismos datos.

Con `H = ((4 * inputSize f) * 2^|Agt|) * moveVolume C E`, la cota es
`600 * ((8*H + 2) * (19*H + 2))`.

El contador comienza con las adyacencias y el vector Büchi ya disponibles.
No carga la construcción de arena, la búsqueda inicial, la lectura/parser de
entrada ni la codificación lógica no computable de coaliciones como predicados.
La entrada ejecutable con códigos booleanos y el puente lógico `encodeCoal`
se mantienen diferenciados. No es una medida de segundos, memoria física,
coste en bits, backend Lean, ni una certificación del programa Python.

## Pendientes reales y registros históricos

La equivalencia lógica de la cadena finita ya estaba documentada como cerrada
en `docs/END_TO_END_CORRECTNESS_STATUS.md`; no se repite esa demostración.
Las entradas antiguas de `docs/FORMALIZATION_STATUS.md` son históricas y no
reabren obligaciones posteriormente cerradas. Las cotas de volúmenes y el
enlace del coste del solver con la entrada ATL ya están en
`ACGFiniteATLSolverCost.lean` y sus dependencias, incluidas en el build aprobado.
El coste de construir la arena y una suma instrumentada de todo el
procedimiento siguen siendo una obligación distinta de contar vértices/aristas.

`ACGFiniteDirectSuccessors.lean` y `ACGFiniteDirectAdjacency.lean` están
presentes como una ruta alternativa. El segundo declara correspondencia de
aristas, no una instrumentación de su coste. No son los constructores usados
por el certificado actual y no figuran como objetivos explícitos en el
`lakefile.toml` consultado. No se certifican por mera presencia en la rama.

Siguiente bloque técnico: precisar y verificar el coste del constructor que
realmente se use, preservando la numeración y la correspondencia ya probadas;
después componerlo con compilación y solver bajo un modelo de coste explícito.
No eliminar sin prueba el factor de enumeración `2^|Agt|` para agentes variables.
No atribuir al constructor expandido las constantes exactas de la arena
reducida de la tesis como si fuesen la misma representación.

## Persistencia y materiales no modificados

El código corregido está guardado en GitHub en el commit indicado; este
checkpoint se añade después como documentación. Las actualizaciones de
checkpoint/README no modifican el código compilado y llevan `[skip ci]`.
No deben presentarse como una nueva ejecución Lean sobre esos commits de texto.
La rama `main` sigue en `2fb903229edc2ffba8e0e3b33d9468c08a2150bb`.
No se ha fusionado, borrado historia ni publicado documentación con docgen.

Python: `david-arruga/Compilation-from-ATL-to-ACG`, rama
`codex/thesis-alignment`, punta consultada
`c4976e646a15616ad79f997f9ba4c63f6735a0d8`. Sin cambios ni experimentos nuevos.

LaTeX: se consultó `ESTADO_DOCUMENTAL_RECUPERADO.md`; el snapshot recuperado
por contenido es v0.29. MAIN_REVISADO SHA-256:
`e70a4127f18b79167072c63f80928311b53be1a2232b384cccead91e30bfaa9b`.
La nota no establece ausencia de entregas posteriores. No se modificó MAIN,
no se compiló LaTeX y no se entrega una revisión de la tesis en este bloque.
Una nota de continuidad no sustituye el futuro MAIN actualizado.

## Fuentes exactas

- Código: https://github.com/david-arruga/ATL-LEAN/commit/e7f1c451efde191f49f34735915960f42801c0fe
- Comprobación: https://github.com/david-arruga/ATL-LEAN/actions/runs/35326922544
- Trabajo: https://github.com/david-arruga/ATL-LEAN/actions/runs/35326922544/job/105542005283
- Certificado: https://github.com/david-arruga/ATL-LEAN/blob/e7f1c451efde191f49f34735915960f42801c0fe/ACGFiniteATLDecisionCertificate.lean
