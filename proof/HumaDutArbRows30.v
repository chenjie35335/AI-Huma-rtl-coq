From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows30.
Definition lines120 := [
  Path (L 44124 7 535) (L 44125 25 1049) (L 44160 93 81) (L 44161 190 679);
  Path (L 44122 7 407) (L 44123 25 921) (L 44158 91 60) (L 44159 189 131);
  Path (L 44120 7 279) (L 44121 25 793) (L 44156 90 28) (L 44157 163 334);
  Path (L 44118 7 151) (L 44119 25 665) (L 44154 88 92) (L 44155 162 206);
  Path (L 44116 7 23) (L 44117 25 537) (L 44152 87 60) (L 44153 161 260);
  Path (L 44114 6 1314) (L 44115 25 409) (L 44150 86 28) (L 44151 160 209);
  Path (L 44112 6 1186) (L 44113 25 281) (L 44148 84 92) (L 44149 157 99);
  Path (L 44110 6 1058) (L 44111 25 153) (L 44146 83 60) (L 44147 155 130);
  Path (L 44108 6 930) (L 44109 25 25) (L 44144 82 28) (L 44145 133 164);
  Path (L 44106 6 802) (L 44107 24 1026) (L 44142 80 92) (L 44143 130 895);
  Path (L 44103 6 674) (L 44105 24 898) (L 44140 79 60) (L 44141 129 472);
  Path (L 44101 6 546) (L 44102 24 770) (L 44138 78 28) (L 44139 123 1019);
  Path (L 44099 6 418) (L 44100 24 642) (L 44136 76 92) (L 44137 121 323);
  Path (L 44097 6 290) (L 44098 24 514) (L 44134 75 60) (L 44135 118 326);
  Path (L 44095 6 162) (L 44096 24 386) (L 44131 74 28) (L 44133 114 508);
  Path (L 44093 6 34) (L 44094 24 258) (L 44129 72 92) (L 44130 107 832);
  Path (L 44091 5 1135) (L 44092 24 130) (L 44127 71 60) (L 44128 103 1085);
  Path (L 44089 5 1007) (L 44090 24 2) (L 44126 70 28) (L 44126 70 28)].
Definition lines121 := [
  Path (L 44199 7 536) (L 44200 25 1050) (L 44235 93 83) (L 44236 190 680);
  Path (L 44197 7 408) (L 44198 25 922) (L 44233 91 61) (L 44234 189 132);
  Path (L 44195 7 280) (L 44196 25 794) (L 44231 90 29) (L 44232 163 335);
  Path (L 44193 7 152) (L 44194 25 666) (L 44229 88 93) (L 44230 162 207);
  Path (L 44191 7 24) (L 44192 25 538) (L 44227 87 61) (L 44228 161 261);
  Path (L 44189 6 1315) (L 44190 25 410) (L 44225 86 29) (L 44226 160 210);
  Path (L 44186 6 1187) (L 44187 25 282) (L 44223 84 93) (L 44224 157 100);
  Path (L 44184 6 1059) (L 44185 25 154) (L 44221 83 61) (L 44222 155 131);
  Path (L 44182 6 931) (L 44183 25 26) (L 44219 82 29) (L 44220 133 165);
  Path (L 44180 6 803) (L 44181 24 1027) (L 44217 80 93) (L 44218 130 896);
  Path (L 44178 6 675) (L 44179 24 899) (L 44214 79 61) (L 44215 129 473);
  Path (L 44176 6 547) (L 44177 24 771) (L 44212 78 29) (L 44213 123 1020);
  Path (L 44174 6 419) (L 44175 24 643) (L 44210 76 93) (L 44211 121 324);
  Path (L 44172 6 291) (L 44173 24 515) (L 44208 75 61) (L 44209 118 327);
  Path (L 44170 6 163) (L 44171 24 387) (L 44206 74 29) (L 44207 114 509);
  Path (L 44168 6 35) (L 44169 24 259) (L 44204 72 93) (L 44205 107 833);
  Path (L 44166 5 1136) (L 44167 24 131) (L 44202 71 61) (L 44203 103 1086);
  Path (L 44164 5 1008) (L 44165 24 3) (L 44201 70 29) (L 44201 70 29)].
Definition lines122 := [
  Path (L 44274 7 537) (L 44275 25 1051) (L 44310 93 85) (L 44311 190 681);
  Path (L 44271 7 409) (L 44273 25 923) (L 44308 91 62) (L 44309 189 133);
  Path (L 44269 7 281) (L 44270 25 795) (L 44306 90 30) (L 44307 163 336);
  Path (L 44267 7 153) (L 44268 25 667) (L 44304 88 94) (L 44305 162 208);
  Path (L 44265 7 25) (L 44266 25 539) (L 44302 87 62) (L 44303 161 262);
  Path (L 44263 6 1316) (L 44264 25 411) (L 44299 86 30) (L 44301 160 211);
  Path (L 44261 6 1188) (L 44262 25 283) (L 44297 84 94) (L 44298 157 101);
  Path (L 44259 6 1060) (L 44260 25 155) (L 44295 83 62) (L 44296 155 132);
  Path (L 44257 6 932) (L 44258 25 27) (L 44293 82 30) (L 44294 133 166);
  Path (L 44255 6 804) (L 44256 24 1028) (L 44291 80 94) (L 44292 130 897);
  Path (L 44253 6 676) (L 44254 24 900) (L 44289 79 62) (L 44290 129 474);
  Path (L 44251 6 548) (L 44252 24 772) (L 44287 78 30) (L 44288 123 1021);
  Path (L 44249 6 420) (L 44250 24 644) (L 44285 76 94) (L 44286 121 325);
  Path (L 44247 6 292) (L 44248 24 516) (L 44283 75 62) (L 44284 118 328);
  Path (L 44245 6 164) (L 44246 24 388) (L 44281 74 30) (L 44282 114 510);
  Path (L 44243 6 36) (L 44244 24 260) (L 44279 72 94) (L 44280 107 834);
  Path (L 44240 5 1137) (L 44242 24 132) (L 44277 71 62) (L 44278 103 1087);
  Path (L 44238 5 1009) (L 44239 24 4) (L 44276 70 30) (L 44276 70 30)].
Definition lines123 := [
  Path (L 44348 7 538) (L 44349 25 1052) (L 44385 93 87) (L 44386 190 682);
  Path (L 44346 7 410) (L 44347 25 924) (L 44382 91 63) (L 44383 189 134);
  Path (L 44344 7 282) (L 44345 25 796) (L 44380 90 31) (L 44381 163 337);
  Path (L 44342 7 154) (L 44343 25 668) (L 44378 88 95) (L 44379 162 209);
  Path (L 44340 7 26) (L 44341 25 540) (L 44376 87 63) (L 44377 161 263);
  Path (L 44338 6 1317) (L 44339 25 412) (L 44374 86 31) (L 44375 160 212);
  Path (L 44336 6 1189) (L 44337 25 284) (L 44372 84 95) (L 44373 157 102);
  Path (L 44334 6 1061) (L 44335 25 156) (L 44370 83 63) (L 44371 155 133);
  Path (L 44332 6 933) (L 44333 25 28) (L 44368 82 31) (L 44369 133 167);
  Path (L 44330 6 805) (L 44331 24 1029) (L 44366 80 95) (L 44367 130 898);
  Path (L 44328 6 677) (L 44329 24 901) (L 44364 79 63) (L 44365 129 475);
  Path (L 44326 6 549) (L 44327 24 773) (L 44362 78 31) (L 44363 123 1022);
  Path (L 44323 6 421) (L 44324 24 645) (L 44360 76 95) (L 44361 121 326);
  Path (L 44321 6 293) (L 44322 24 517) (L 44358 75 63) (L 44359 118 329);
  Path (L 44319 6 165) (L 44320 24 389) (L 44356 74 31) (L 44357 114 511);
  Path (L 44317 6 37) (L 44318 24 261) (L 44354 72 95) (L 44355 107 835);
  Path (L 44315 5 1138) (L 44316 24 133) (L 44351 71 63) (L 44352 103 1088);
  Path (L 44313 5 1010) (L 44314 24 5) (L 44350 70 31) (L 44350 70 31)].
Local Lemma checked :
  ArbCheck.verified 120%nat lines120 /\
  ArbCheck.verified 121%nat lines121 /\
  ArbCheck.verified 122%nat lines122 /\
  ArbCheck.verified 123%nat lines123.
Proof.
  apply (ArbCheck.certify [
    false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;true;true;false;false;false;false;false;false;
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
Lemma cert120 : exists r, nth_error PrfUpdate.rows 120 = Some r /\ wiring 120 r lines120.
Proof. exact (proj1 checked). Qed.
Lemma cert121 : exists r, nth_error PrfUpdate.rows 121 = Some r /\ wiring 121 r lines121.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert122 : exists r, nth_error PrfUpdate.rows 122 = Some r /\ wiring 122 r lines122.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert123 : exists r, nth_error PrfUpdate.rows 123 = Some r /\ wiring 123 r lines123.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows30.
