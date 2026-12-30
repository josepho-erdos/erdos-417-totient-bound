# Erdős 417 · Diario de investigación

**Josepho · 30 de diciembre de 2026**

## Punto de partida

El [enunciado de Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7db2ea3b91bfbd0ab620215163e6c488bbb916d5/FormalConjectures/ErdosProblems/417.lean) pregunta por un límite. El [informe de Erdős Problem a Day](https://erdosproblemaday.com/report/417) y varias aportaciones públicas calculan valores del cociente. Una tabla larga da pistas, pero no decide la convergencia.

El [trabajo de OpenAI sobre totientes](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/An-asymptotic-formula-for-the-number-of-totients-September-25-2026/An-asymptotic-formula-for-the-number-of-totients-September-25-2026.pdf) proporciona una ley de escala y controla las representaciones excepcionales de los valores de la función de Euler. El límite inferior estrictamente mayor que uno sale de su teorema 2.2. La [nota de LeanMeanBean](https://github.com/LeanMeanBean/417/blob/main/417.pdf) usa el promedio de $v/\ell(v)$ y obtiene una cota superior de 2,195202. El objetivo fue reducir esa cota. Los resultados sobre funciones L de `constantterm/gln` no se utilizan aquí.

## Qué se probó

1. **Borrar factores primos.** Si $p^e$ divide exactamente al menor argumento, quitar esa potencia deja otra preimagen. Sumar estas cotas por separado cuenta muchas veces los mismos valores. Conservamos la idea para primos mayores que 257.
2. **Agrupar los primos pequeños.** Para el factor que contiene todas sus potencias hay que tomar la menor preimagen posible dentro del conjunto de primos permitido. Un primer reparto de pesos sobre divisores dio estimaciones en torno a 1,34. La dificultad era controlar simultáneamente los casos en que un valor se podía proyectar a varios divisores.
3. **Comparar las dos direcciones.** Para $v=tu$ se puede sustituir la parte de primos pequeños tanto en una preimagen de $u$ como en una de $v$. Las dos sustituciones dan cotas opuestas para $\ell(u)/\ell(v)$. Si esas cotas coinciden, la unicidad obliga a que los dos estados estén emparejados. Este detalle elimina empates que, contados como posibilidades independientes, empeoraban la estimación.
4. **Buscar un certificado corto.** Una búsqueda por programación lineal sobre una tabla acotada a 30 000 sugirió las desigualdades con $tj\le520$. Se redondearon los coeficientes a millonésimas y se conservaron 50 pesos positivos. La prueba final evalúa estos pesos fijos sobre una tabla mucho mayor. No presupone que sean óptimos.
5. **Acotar la parte omitida.** Contar todas las preimágenes con multiplicidad daba demasiado margen. En cambio, se toma el primer primo que hace superar el corte. Para un totiente parcial dado basta una división, independientemente de cuántas preimágenes lo produzcan. Una serie geométrica controla los exponentes superiores.

## Revisión adversarial y repetición

Una segunda instancia de GPT-6 en Codex intentó refutar la comparación, la proyección, el tratamiento de los empates, los signos, la uniformidad al variar el primo mayor y los dos pasos a sumas infinitas. Contrastó los pasos usados con el preprint y la nota anterior. No encontró un error que invalidase la deducción. Comparte modelo con el autor del borrador y no sustituye una revisión humana.

- `python -I verify.py` reconstruye 283 995 estados y comprueba la cota con enteros. Todos los redondeos de las cotas se hacen hacia arriba.
- `python -I audit.py` recorre los estados en orden decreciente al incorporar cada primo, vuelve a acumular por separado los términos entrantes y salientes y utiliza denominadores comunes. Comprueba por criba directa cuatro tablas hasta 20 000. Hay 94 497 residuos positivos.
- `python -I stress.py` reconstruye por criba las preimágenes mínimas de los 8 563 totientes hasta 40 000. Con seis pares de parámetros comprueba 37 757 proyecciones, de ellas 31 048 empates, 3 806 comparaciones estrictas y 2 903 salidas de la tabla. Pone a prueba 62 443 implicaciones de los selectores y 1 056 primeros cruces. Es una prueba de control del razonamiento en un rango finito.

No se ejecutó el proyecto Lean de OpenAI. Ningún programa de este repositorio comprueba las demostraciones internas de su preprint.

## Comprobación de precedentes

Consultas del 30 de diciembre de 2026, sin pretensión de exhaustividad.

- [Erdős Problem a Day](https://erdosproblemaday.com/problem/417) mostraba siete entregas. Revisamos [rn3xbb](https://erdosproblemaday.com/submission/rn3xbb), [sbn56t](https://erdosproblemaday.com/submission/sbn56t), [z862a5](https://erdosproblemaday.com/submission/z862a5), [kcm2aq](https://erdosproblemaday.com/submission/kcm2aq), [fpgam4](https://erdosproblemaday.com/submission/fpgam4), [x3vb3b](https://erdosproblemaday.com/submission/x3vb3b) y [wbnzj7](https://erdosproblemaday.com/submission/wbnzj7). Sus resultados principales eran recuentos en intervalos finitos.
- [MathMining](https://mathmining.xyz/) también registraba aportes parciales al problema. No se observó una solución completa verificada.
- Las búsquedas en GitHub para [erdos-417](https://github.com/search?q=erdos-417&type=repositories), [erdos 417](https://github.com/search?q=erdos+417&type=repositories) y las palabras «totient», «417» y «ratio» localizaron recuentos y proyectos de formalización. El precedente analítico localizado es la cota de LeanMeanBean, también reseñada en [la ficha de Plasma](https://erdosproblems.ai/wiki/problems/arithmetic_functions/E0417).
- En [TheJustinSunPrize/awards](https://github.com/TheJustinSunPrize/awards/pulls?q=is%3Apr+%22417%22) también buscamos el identificador de catálogo [JSP-000344](https://github.com/TheJustinSunPrize/awards/pulls?q=is%3Apr+%22JSP-000344%22). La [propuesta 479](https://github.com/TheJustinSunPrize/awards/pull/479) trata la desigualdad $V'\le V$. Los [archivos de la propuesta 3595](https://github.com/TheJustinSunPrize/awards/pull/3595/files) no demuestran la cota de este trabajo.
- En las 200 entradas de [Palomar Recent](https://data.palomar-registry.org/recent.json) no se encontró el mismo resultado. Este índice cubre solo las publicaciones recientes.

El límite sigue abierto. El avance propuesto es la transición entre estados y su aplicación a una cota explícita independiente de la fase asintótica.
