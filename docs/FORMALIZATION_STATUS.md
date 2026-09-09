# Estado de la formalización

## Referencia y alcance

La referencia matemática acordada es MAIN_REVISADO.tex, revisión v0.19,
incluida en TESIS_REVISION_v01.zip. El PDF antiguo no es la referencia de las
pruebas de soundness y completeness. Este registro no sustituye el LaTeX ni
afirma que toda la tesis esté formalizada.

El trabajo se mantiene en codex/lean-baseline; main se conserva.
Centraltheorem fue eliminado por el autor y no debe recuperarse.
Centraltheorem2 sigue siendo material previo pendiente de revisión.

## CGS.lean

Se conservan las definiciones de movimientos, decisiones conjuntas, CGS,
movimientos de coalición, resultados, estrategias sobre historias y
contramovimientos.

CGS.InThesisScope expresa finitud de proposiciones y agentes y no vacuidad
de agentes. No se exige finitud de estados. El estado inicial ya garantiza
que hay estados y num_moves_pos garantiza al menos un movimiento local.
Este predicado no se ha incorporado todavía a los teoremas globales:
habrá que exigir las hipótesis necesarias explícitamente.

Resultados demostrados:

- restrict_combine_left y restrict_combine_right: combinar movimientos y
  restringir recupera los movimientos originales.
- combine_restrictions: las dos restricciones reconstruyen una decisión.
- coalitionMove_has_extension: todo movimiento de coalición admite extensión.
- moveOutcome_iff_complement: equivalencia entre resultados y combinaciones
  con movimientos del complemento.
- moveOutcome_nonempty y successor_exists: existencia de resultados y sucesores.
- emptyCoalitionMove_unique, emptyCoalition_outcome_iff y
  fullCoalition_outcome_iff: casos extremos de coaliciones.
- goranko_van_drimmelen: dualidad de un paso, sustituyendo el sorry original.

defaultMove, defaultJointDecision y defaultCoalitionMove proporcionan
elecciones válidas mediante el movimiento local 1.

La dualidad trata un contramovimiento que responde a cada movimiento de A.
No identifica esa respuesta con una estrategia ordinaria independiente de
la coalición complementaria. La demostración usa lógica clásica y elección;
estos lemas no necesitan las hipótesis de finitud del ámbito de la tesis.

## ATL.lean: historias y semántica de un paso

Se conserva el contenido matemático de Path, pathHistory, Strategy, out_paths
y models. Path pasa de def a abbrev para que Lean despliegue su tipo durante
la aplicación de lemas; sigue siendo exactamente Nat → S. Path es una
secuencia de estados; la legalidad de sus transiciones está garantizada
cuando se demuestra out_paths.

history_not_empty deja de ser un axioma. Se demuestran también
pathHistory_length, pathHistory_zero, pathHistory_succ, pathHistory_getLast
y pathHistory_getElem. Estas pruebas enlazan las listas de estados con la
notación matemática λ[0] ... λ[n], incluido el caso inicial singleton.

out_paths_isSuccessor demuestra que cada paso de un resultado de estrategia
es una transición legal del CGS. defaultStrategy proporciona movimientos
legales incluso en historias que no son computaciones.

strategyNext, strategyHistory y strategyPath construyen un resultado
compatible mediante elección de sucesores legales y recursión sobre Nat.
strategyPath_history identifica sus prefijos; strategyPath_is_outcome
demuestra compatibilidad. out_paths_nonempty establece que toda estrategia
tiene un resultado desde cualquier estado. No requiere finitud de S ni usa
los axiomas de despliegue temporal.

enforce_implies_cannot_avoid deja de ser un axioma: la prueba combina los
movimientos de las dos coaliciones y obtiene un sucesor común.
models_dual_ax_iff_counterMove conecta el dual de next con los
contramovimientos mediante la dualidad de CGS. No afirma equivalencia entre
la capacidad de A y el dual de la capacidad del complemento.

Los ejemplos con #check siguen siendo comprobaciones de tipos, no pruebas
de satisfacción. Se ha corregido el comentario para hacerlo explícito.

## Próximas obligaciones

Antes de los despliegues temporales, demostrar extensión de un sucesor
prescrito a un resultado infinito y las operaciones de continuación y
composición de estrategias. Estas propiedades permitirán justificar el
puente completo entre la semántica de next con movimientos y con estrategias.

Persisten como axiomas ag_unfold, au_unfold, neg_ag_unfold y neg_au_unfold.
También queda revisar normalización, clausura y los módulos posteriores.
La compilación conjunta no convierte estas suposiciones en teoremas.

## Validación

Comprobación completa correcta en GitHub Actions:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34394313999

Commit comprobado: 056bc436942148d2f4b761ae6bc0a0581dcd04ca.
El código CGS fue introducido en b709dfcbafa916f9b5ad83c6c7915a7d8291c449.
lake build finalizó correctamente (146 trabajos), con todos los objetivos
del lakefile, incluido Centraltheorem2. Persisten advertencias de estilo.

Consultas #print axioms comprobadas en el registro:

- goranko_van_drimmelen: propext, choice, Quot.sound.
- moveOutcome_iff_complement: propext, choice, Quot.sound.
- fullCoalition_outcome_iff: Quot.sound.

Estas tres consultas no contienen sorryAx ni axiomas propios del proyecto.
CGS.lean ya no contiene pruebas sorry. Esto no certifica los axiomas o
enunciados del resto del repositorio.

La generación de documentación queda reservada a main en el workflow; las
ramas de revisión conservan la compilación y las comprobaciones de Lean.

### Validación del bloque ATL

GitHub Actions finalizó correctamente:
https://github.com/david-arruga/ATL-LEAN/actions/runs/34397473684

Commit de código comprobado: 04579052e911b7a8a65c3292279f5bde86ee845a.
lake build finalizó correctamente (146 trabajos), incluido el recompilado
de ATL y de los módulos dependientes. Persisten advertencias de estilo.

Dependencias observadas con #print axioms:

- history_not_empty: propext.
- pathHistory_getLast: propext, Quot.sound.
- out_paths_isSuccessor: propext, Quot.sound.
- out_paths_nonempty: propext, choice, Quot.sound.
- enforce_implies_cannot_avoid: propext, choice, Quot.sound.
- models_dual_ax_iff_counterMove: propext, choice, Quot.sound.

Ninguna de estas seis consultas contiene sorryAx ni axiomas propios del
proyecto. En particular, no dependen de los despliegues temporales pendientes.
Los errores intermedios de simplificación y transporte dependiente quedaron
resueltos en el commit comprobado; no se debilitaron los enunciados.
