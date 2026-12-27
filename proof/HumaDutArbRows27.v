From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows27.
Definition lines108 := [
  Path (L 43210 7 523) (L 43211 25 1037) (L 43247 93 57) (L 43248 190 667);
  Path (L 43208 7 395) (L 43209 25 909) (L 43245 91 48) (L 43246 189 119);
  Path (L 43206 7 267) (L 43207 25 781) (L 43243 90 16) (L 43244 163 322);
  Path (L 43204 7 139) (L 43205 25 653) (L 43240 88 80) (L 43242 162 194);
  Path (L 43202 7 11) (L 43203 25 525) (L 43238 87 48) (L 43239 161 248);
  Path (L 43200 6 1302) (L 43201 25 397) (L 43236 86 16) (L 43237 160 197);
  Path (L 43198 6 1174) (L 43199 25 269) (L 43234 84 80) (L 43235 157 87);
  Path (L 43196 6 1046) (L 43197 25 141) (L 43232 83 48) (L 43233 155 118);
  Path (L 43194 6 918) (L 43195 25 13) (L 43230 82 16) (L 43231 133 152);
  Path (L 43192 6 790) (L 43193 24 1014) (L 43228 80 80) (L 43229 130 883);
  Path (L 43190 6 662) (L 43191 24 886) (L 43226 79 48) (L 43227 129 460);
  Path (L 43188 6 534) (L 43189 24 758) (L 43224 78 16) (L 43225 123 1007);
  Path (L 43186 6 406) (L 43187 24 630) (L 43222 76 80) (L 43223 121 311);
  Path (L 43184 6 278) (L 43185 24 502) (L 43220 75 48) (L 43221 118 314);
  Path (L 43180 6 150) (L 43183 24 374) (L 43218 74 16) (L 43219 114 496);
  Path (L 43178 6 22) (L 43179 24 246) (L 43216 72 80) (L 43217 107 820);
  Path (L 43176 5 1123) (L 43177 24 118) (L 43214 71 48) (L 43215 103 1073);
  Path (L 43174 5 995) (L 43175 23 1019) (L 43213 70 16) (L 43213 70 16)].
Definition lines109 := [
  Path (L 43286 7 524) (L 43287 25 1038) (L 43322 93 59) (L 43323 190 668);
  Path (L 43284 7 396) (L 43285 25 910) (L 43320 91 49) (L 43321 189 120);
  Path (L 43282 7 268) (L 43283 25 782) (L 43318 90 17) (L 43319 163 323);
  Path (L 43280 7 140) (L 43281 25 654) (L 43316 88 81) (L 43317 162 195);
  Path (L 43278 7 12) (L 43279 25 526) (L 43314 87 49) (L 43315 161 249);
  Path (L 43275 6 1303) (L 43276 25 398) (L 43312 86 17) (L 43313 160 198);
  Path (L 43273 6 1175) (L 43274 25 270) (L 43310 84 81) (L 43311 157 88);
  Path (L 43271 6 1047) (L 43272 25 142) (L 43308 83 49) (L 43309 155 119);
  Path (L 43269 6 919) (L 43270 25 14) (L 43306 82 17) (L 43307 133 153);
  Path (L 43267 6 791) (L 43268 24 1015) (L 43304 80 81) (L 43305 130 884);
  Path (L 43264 6 663) (L 43265 24 887) (L 43302 79 49) (L 43303 129 461);
  Path (L 43262 6 535) (L 43263 24 759) (L 43300 78 17) (L 43301 123 1008);
  Path (L 43260 6 407) (L 43261 24 631) (L 43298 76 81) (L 43299 121 312);
  Path (L 43258 6 279) (L 43259 24 503) (L 43296 75 49) (L 43297 118 315);
  Path (L 43256 6 151) (L 43257 24 375) (L 43293 74 17) (L 43294 114 497);
  Path (L 43254 6 23) (L 43255 24 247) (L 43291 72 81) (L 43292 107 821);
  Path (L 43252 5 1124) (L 43253 24 119) (L 43289 71 49) (L 43290 103 1074);
  Path (L 43250 5 996) (L 43251 23 1020) (L 43288 70 17) (L 43288 70 17)].
Definition lines110 := [
  Path (L 43361 7 525) (L 43362 25 1039) (L 43397 93 61) (L 43398 190 669);
  Path (L 43359 7 397) (L 43360 25 911) (L 43395 91 50) (L 43396 189 121);
  Path (L 43357 7 269) (L 43358 25 783) (L 43393 90 18) (L 43394 163 324);
  Path (L 43355 7 141) (L 43356 25 655) (L 43391 88 82) (L 43392 162 196);
  Path (L 43353 7 13) (L 43354 25 527) (L 43389 87 50) (L 43390 161 250);
  Path (L 43350 6 1304) (L 43352 25 399) (L 43387 86 18) (L 43388 160 199);
  Path (L 43348 6 1176) (L 43349 25 271) (L 43385 84 82) (L 43386 157 89);
  Path (L 43346 6 1048) (L 43347 25 143) (L 43383 83 50) (L 43384 155 120);
  Path (L 43344 6 920) (L 43345 25 15) (L 43381 82 18) (L 43382 133 154);
  Path (L 43342 6 792) (L 43343 24 1016) (L 43378 80 82) (L 43380 130 885);
  Path (L 43340 6 664) (L 43341 24 888) (L 43376 79 50) (L 43377 129 462);
  Path (L 43338 6 536) (L 43339 24 760) (L 43374 78 18) (L 43375 123 1009);
  Path (L 43336 6 408) (L 43337 24 632) (L 43372 76 82) (L 43373 121 313);
  Path (L 43334 6 280) (L 43335 24 504) (L 43370 75 50) (L 43371 118 316);
  Path (L 43332 6 152) (L 43333 24 376) (L 43368 74 18) (L 43369 114 498);
  Path (L 43330 6 24) (L 43331 24 248) (L 43366 72 82) (L 43367 107 822);
  Path (L 43328 5 1125) (L 43329 24 120) (L 43364 71 50) (L 43365 103 1075);
  Path (L 43326 5 997) (L 43327 23 1021) (L 43363 70 18) (L 43363 70 18)].
Definition lines111 := [
  Path (L 43436 7 526) (L 43437 25 1040) (L 43473 93 63) (L 43474 190 670);
  Path (L 43434 7 398) (L 43435 25 912) (L 43471 91 51) (L 43472 189 122);
  Path (L 43432 7 270) (L 43433 25 784) (L 43469 90 19) (L 43470 163 325);
  Path (L 43430 7 142) (L 43431 25 656) (L 43467 88 83) (L 43468 162 197);
  Path (L 43428 7 14) (L 43429 25 528) (L 43465 87 51) (L 43466 161 251);
  Path (L 43426 6 1305) (L 43427 25 400) (L 43462 86 19) (L 43463 160 200);
  Path (L 43423 6 1177) (L 43424 25 272) (L 43460 84 83) (L 43461 157 90);
  Path (L 43421 6 1049) (L 43422 25 144) (L 43458 83 51) (L 43459 155 121);
  Path (L 43419 6 921) (L 43420 25 16) (L 43456 82 19) (L 43457 133 155);
  Path (L 43417 6 793) (L 43418 24 1017) (L 43454 80 83) (L 43455 130 886);
  Path (L 43415 6 665) (L 43416 24 889) (L 43452 79 51) (L 43453 129 463);
  Path (L 43413 6 537) (L 43414 24 761) (L 43450 78 19) (L 43451 123 1010);
  Path (L 43411 6 409) (L 43412 24 633) (L 43448 76 83) (L 43449 121 314);
  Path (L 43409 6 281) (L 43410 24 505) (L 43446 75 51) (L 43447 118 317);
  Path (L 43407 6 153) (L 43408 24 377) (L 43444 74 19) (L 43445 114 499);
  Path (L 43405 6 25) (L 43406 24 249) (L 43441 72 83) (L 43442 107 823);
  Path (L 43402 5 1126) (L 43403 24 121) (L 43439 71 51) (L 43440 103 1076);
  Path (L 43400 5 998) (L 43401 23 1022) (L 43438 70 19) (L 43438 70 19)].
Local Lemma checked :
  ArbCheck.verified 108%nat lines108 /\
  ArbCheck.verified 109%nat lines109 /\
  ArbCheck.verified 110%nat lines110 /\
  ArbCheck.verified 111%nat lines111.
Proof.
  apply (ArbCheck.certify [
    false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;true;true;true;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;true;true;true;false;true;true;true;false;true;true;
    true;false;true;true;true;false;true;true;true;false;true;true;false;true;false;false;
    false;false;false;false;false;false;false;true;false;false;false;true;false;false;false;false;
    false;false;true;false;false;false;true;false;false;true;false;true;false;false;false;false;
    false;true;true;false;false;true;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;true;false;true;false;false;
    true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;true;true]).
  vm_compute. reflexivity.
Qed.
Lemma cert108 : exists r, nth_error PrfUpdate.rows 108 = Some r /\ wiring 108 r lines108.
Proof. exact (proj1 checked). Qed.
Lemma cert109 : exists r, nth_error PrfUpdate.rows 109 = Some r /\ wiring 109 r lines109.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert110 : exists r, nth_error PrfUpdate.rows 110 = Some r /\ wiring 110 r lines110.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert111 : exists r, nth_error PrfUpdate.rows 111 = Some r /\ wiring 111 r lines111.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows27.
