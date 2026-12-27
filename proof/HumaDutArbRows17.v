From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows17.
Definition lines68 := [
  Path (L 40196 7 483) (L 40197 25 997) (L 40233 92 100) (L 40234 190 627);
  Path (L 40194 7 355) (L 40195 25 869) (L 40231 91 8) (L 40232 189 79);
  Path (L 40192 7 227) (L 40193 25 741) (L 40229 89 72) (L 40230 163 282);
  Path (L 40190 7 99) (L 40191 25 613) (L 40227 88 40) (L 40228 162 154);
  Path (L 40187 6 1390) (L 40189 25 485) (L 40225 87 8) (L 40226 161 208);
  Path (L 40185 6 1262) (L 40186 25 357) (L 40223 85 72) (L 40224 160 157);
  Path (L 40183 6 1134) (L 40184 25 229) (L 40221 84 40) (L 40222 157 47);
  Path (L 40181 6 1006) (L 40182 25 101) (L 40219 83 8) (L 40220 155 78);
  Path (L 40179 6 878) (L 40180 24 1102) (L 40216 81 72) (L 40218 133 112);
  Path (L 40177 6 750) (L 40178 24 974) (L 40214 80 40) (L 40215 130 843);
  Path (L 40175 6 622) (L 40176 24 846) (L 40212 79 8) (L 40213 129 420);
  Path (L 40173 6 494) (L 40174 24 718) (L 40210 77 72) (L 40211 123 967);
  Path (L 40171 6 366) (L 40172 24 590) (L 40208 76 40) (L 40209 121 271);
  Path (L 40169 6 238) (L 40170 24 462) (L 40205 75 8) (L 40207 118 274);
  Path (L 40167 6 110) (L 40168 24 334) (L 40203 73 72) (L 40204 114 456);
  Path (L 40165 5 1211) (L 40166 24 206) (L 40201 72 40) (L 40202 107 780);
  Path (L 40163 5 1083) (L 40164 24 78) (L 40199 71 8) (L 40200 103 1033);
  Path (L 40161 5 955) (L 40162 23 979) (L 40198 69 106) (L 40198 69 106)].
Definition lines69 := [
  Path (L 40271 7 484) (L 40272 25 998) (L 40308 92 102) (L 40309 190 628);
  Path (L 40269 7 356) (L 40270 25 870) (L 40306 91 9) (L 40307 189 80);
  Path (L 40267 7 228) (L 40268 25 742) (L 40304 89 73) (L 40305 163 283);
  Path (L 40265 7 100) (L 40266 25 614) (L 40302 88 41) (L 40303 162 155);
  Path (L 40263 6 1391) (L 40264 25 486) (L 40299 87 9) (L 40300 161 209);
  Path (L 40261 6 1263) (L 40262 25 358) (L 40297 85 73) (L 40298 160 158);
  Path (L 40259 6 1135) (L 40260 25 230) (L 40295 84 41) (L 40296 157 48);
  Path (L 40257 6 1007) (L 40258 25 102) (L 40293 83 9) (L 40294 155 79);
  Path (L 40255 6 879) (L 40256 24 1103) (L 40291 81 73) (L 40292 133 113);
  Path (L 40253 6 751) (L 40254 24 975) (L 40289 80 41) (L 40290 130 844);
  Path (L 40251 6 623) (L 40252 24 847) (L 40287 79 9) (L 40288 129 421);
  Path (L 40249 6 495) (L 40250 24 719) (L 40285 77 73) (L 40286 123 968);
  Path (L 40247 6 367) (L 40248 24 591) (L 40283 76 41) (L 40284 121 272);
  Path (L 40245 6 239) (L 40246 24 463) (L 40281 75 9) (L 40282 118 275);
  Path (L 40243 6 111) (L 40244 24 335) (L 40279 73 73) (L 40280 114 457);
  Path (L 40240 5 1212) (L 40241 24 207) (L 40277 72 41) (L 40278 107 781);
  Path (L 40238 5 1084) (L 40239 24 79) (L 40275 71 9) (L 40276 103 1034);
  Path (L 40236 5 956) (L 40237 23 980) (L 40274 69 107) (L 40274 69 107)].
Definition lines70 := [
  Path (L 40346 7 485) (L 40347 25 999) (L 40382 92 104) (L 40383 190 629);
  Path (L 40344 7 357) (L 40345 25 871) (L 40380 91 10) (L 40381 189 81);
  Path (L 40342 7 229) (L 40343 25 743) (L 40378 89 74) (L 40379 163 284);
  Path (L 40340 7 101) (L 40341 25 615) (L 40376 88 42) (L 40377 162 156);
  Path (L 40338 6 1392) (L 40339 25 487) (L 40374 87 10) (L 40375 161 210);
  Path (L 40336 6 1264) (L 40337 25 359) (L 40372 85 74) (L 40373 160 159);
  Path (L 40334 6 1136) (L 40335 25 231) (L 40370 84 42) (L 40371 157 49);
  Path (L 40332 6 1008) (L 40333 25 103) (L 40368 83 10) (L 40369 155 80);
  Path (L 40330 6 880) (L 40331 24 1104) (L 40366 81 74) (L 40367 133 114);
  Path (L 40328 6 752) (L 40329 24 976) (L 40364 80 42) (L 40365 130 845);
  Path (L 40325 6 624) (L 40327 24 848) (L 40362 79 10) (L 40363 129 422);
  Path (L 40323 6 496) (L 40324 24 720) (L 40360 77 74) (L 40361 123 969);
  Path (L 40321 6 368) (L 40322 24 592) (L 40358 76 42) (L 40359 121 273);
  Path (L 40319 6 240) (L 40320 24 464) (L 40356 75 10) (L 40357 118 276);
  Path (L 40317 6 112) (L 40318 24 336) (L 40353 73 74) (L 40355 114 458);
  Path (L 40315 5 1213) (L 40316 24 208) (L 40351 72 42) (L 40352 107 782);
  Path (L 40313 5 1085) (L 40314 24 80) (L 40349 71 10) (L 40350 103 1035);
  Path (L 40311 5 957) (L 40312 23 981) (L 40348 69 108) (L 40348 69 108)].
Definition lines71 := [
  Path (L 40421 7 486) (L 40422 25 1000) (L 40457 92 106) (L 40458 190 630);
  Path (L 40419 7 358) (L 40420 25 872) (L 40455 91 11) (L 40456 189 82);
  Path (L 40417 7 230) (L 40418 25 744) (L 40453 89 75) (L 40454 163 285);
  Path (L 40415 7 102) (L 40416 25 616) (L 40451 88 43) (L 40452 162 157);
  Path (L 40413 6 1393) (L 40414 25 488) (L 40449 87 11) (L 40450 161 211);
  Path (L 40411 6 1265) (L 40412 25 360) (L 40447 85 75) (L 40448 160 160);
  Path (L 40408 6 1137) (L 40409 25 232) (L 40445 84 43) (L 40446 157 50);
  Path (L 40406 6 1009) (L 40407 25 104) (L 40443 83 11) (L 40444 155 81);
  Path (L 40404 6 881) (L 40405 24 1105) (L 40441 81 75) (L 40442 133 115);
  Path (L 40402 6 753) (L 40403 24 977) (L 40439 80 43) (L 40440 130 846);
  Path (L 40400 6 625) (L 40401 24 849) (L 40436 79 11) (L 40437 129 423);
  Path (L 40398 6 497) (L 40399 24 721) (L 40434 77 75) (L 40435 123 970);
  Path (L 40396 6 369) (L 40397 24 593) (L 40432 76 43) (L 40433 121 274);
  Path (L 40394 6 241) (L 40395 24 465) (L 40430 75 11) (L 40431 118 277);
  Path (L 40392 6 113) (L 40393 24 337) (L 40428 73 75) (L 40429 114 459);
  Path (L 40390 5 1214) (L 40391 24 209) (L 40426 72 43) (L 40427 107 783);
  Path (L 40388 5 1086) (L 40389 24 81) (L 40424 71 11) (L 40425 103 1036);
  Path (L 40386 5 958) (L 40387 23 982) (L 40423 69 109) (L 40423 69 109)].
Local Lemma checked :
  ArbCheck.verified 68%nat lines68 /\
  ArbCheck.verified 69%nat lines69 /\
  ArbCheck.verified 70%nat lines70 /\
  ArbCheck.verified 71%nat lines71.
Proof.
  apply (ArbCheck.certify [
    false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;true;true;true;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;true;false;true;true;true;false;true;true;true;false;true;
    true;true;false;true;true;true;false;true;true;true;false;true;true;false;false;false;
    false;false;false;false;false;false;false;true;false;false;false;true;false;false;false;false;
    false;false;true;false;false;false;true;false;false;true;false;true;false;false;false;false;
    false;true;true;false;false;true;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;true;false;true;false;false;
    true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;true;true]).
  vm_compute. reflexivity.
Qed.
Lemma cert68 : exists r, nth_error PrfUpdate.rows 68 = Some r /\ wiring 68 r lines68.
Proof. exact (proj1 checked). Qed.
Lemma cert69 : exists r, nth_error PrfUpdate.rows 69 = Some r /\ wiring 69 r lines69.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert70 : exists r, nth_error PrfUpdate.rows 70 = Some r /\ wiring 70 r lines70.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert71 : exists r, nth_error PrfUpdate.rows 71 = Some r /\ wiring 71 r lines71.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows17.
