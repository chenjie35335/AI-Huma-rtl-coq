From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.

From Huma Require Import HumaDutReadZero HumaDutArb.
Import ReadZero Arb.
From Huma Require Import HumaDutStqDataPath.
Import StqDataPath.
From Huma Require Import HumaDutStqDataLive.

From Huma Require Import HumaDutWbRobMask HumaDutCsrPathBypassCache HumaDutResult HumaDutResultCheck HumaDutNpcDeepLdIqPrf.
From Huma Require HumaDutGprPermitPins.
From Huma Require Import HumaDutNpcDeepLdIqForwardPins HumaDutNpcDeepStaTlbPrfPort.
Module NpcDeepStaTlbBypass.
Import NpcDeepLdIqForwardPins.
Definition p0:=Route (pt 47026 409 78) (pt 47027 505 511) [
 Path (pt 46874 402 593) (pt 46875 405 241) (pt 46966 409 77) (pt 46967 458 217);
 Path (pt 46872 402 592) (pt 46873 405 240) (pt 46964 409 76) (pt 46965 456 589);
 Path (pt 46869 402 591) (pt 46870 405 239) (pt 46962 409 75) (pt 46963 454 488);
 Path (pt 46867 402 590) (pt 46868 405 238) (pt 46959 409 74) (pt 46960 452 676);
 Path (pt 46865 402 589) (pt 46866 405 237) (pt 46957 409 73) (pt 46958 451 643);
 Path (pt 46863 402 588) (pt 46864 405 236) (pt 46955 409 72) (pt 46956 450 106);
 Path (pt 46861 402 587) (pt 46862 405 235) (pt 46953 409 71) (pt 46954 446 297);
 Path (pt 46859 402 586) (pt 46860 405 234) (pt 46951 409 70) (pt 46952 442 622);
 Path (pt 46857 402 585) (pt 46858 405 233) (pt 46949 409 69) (pt 46950 440 79);
 Path (pt 46855 402 584) (pt 46856 405 232) (pt 46947 409 68) (pt 46948 436 361);
 Path (pt 46853 402 583) (pt 46854 405 231) (pt 46945 409 67) (pt 46946 433 53);
 Path (pt 46851 402 582) (pt 46852 405 230) (pt 46943 409 66) (pt 46944 430 71);
 Path (pt 46849 402 581) (pt 46850 405 229) (pt 46941 409 65) (pt 46942 426 198);
 Path (pt 46847 402 580) (pt 46848 405 228) (pt 46939 409 64) (pt 46940 419 1039);
 Path (pt 46845 402 579) (pt 46846 405 227) (pt 46937 409 63) (pt 46938 418 128);
 Path (pt 46843 402 578) (pt 46844 405 226) (pt 46935 409 62) (pt 46936 416 437);
 Path (pt 46841 402 577) (pt 46842 405 225) (pt 46933 409 61) (pt 46934 415 49);
 Path (pt 46838 402 576) (pt 46839 405 224) (pt 46932 409 60) (pt 46932 409 60)] [
 Path (pt 46929 503 793) (pt 46930 504 538) (pt 47021 623 64) (pt 47022 643 380);
 Path (pt 46927 503 836) (pt 46928 504 580) (pt 47019 623 27) (pt 47020 642 470);
 Path (pt 46925 503 879) (pt 46926 504 622) (pt 47016 622 512) (pt 47018 641 280);
 Path (pt 46923 504 166) (pt 46924 504 664) (pt 47014 622 475) (pt 47015 624 1083);
 Path (pt 46921 402 616) (pt 46922 405 264) (pt 47012 409 101) (pt 47013 473 296);
 Path (pt 46919 402 615) (pt 46920 405 263) (pt 47010 409 100) (pt 47011 470 793);
 Path (pt 46917 402 614) (pt 46918 405 262) (pt 47008 409 99) (pt 47009 466 717);
 Path (pt 46915 402 613) (pt 46916 405 261) (pt 47006 409 98) (pt 47007 465 71);
 Path (pt 46913 402 612) (pt 46914 405 260) (pt 47004 409 97) (pt 47005 463 76);
 Path (pt 46911 402 611) (pt 46912 405 259) (pt 47002 409 96) (pt 47003 458 218);
 Path (pt 46909 402 610) (pt 46910 405 258) (pt 47000 409 95) (pt 47001 456 590);
 Path (pt 46907 402 609) (pt 46908 405 257) (pt 46998 409 94) (pt 46999 454 489);
 Path (pt 46905 402 608) (pt 46906 405 256) (pt 46996 409 93) (pt 46997 452 677);
 Path (pt 46903 402 607) (pt 46904 405 255) (pt 46994 409 92) (pt 46995 451 644);
 Path (pt 46900 402 606) (pt 46901 405 254) (pt 46992 409 91) (pt 46993 450 107);
 Path (pt 46898 402 605) (pt 46899 405 253) (pt 46990 409 90) (pt 46991 446 298);
 Path (pt 46896 402 604) (pt 46897 405 252) (pt 46988 409 89) (pt 46989 442 623);
 Path (pt 46894 402 603) (pt 46895 405 251) (pt 46985 409 88) (pt 46987 440 80);
 Path (pt 46892 402 602) (pt 46893 405 250) (pt 46983 409 87) (pt 46984 436 362);
 Path (pt 46890 402 601) (pt 46891 405 249) (pt 46981 409 86) (pt 46982 433 54);
 Path (pt 46888 402 600) (pt 46889 405 248) (pt 46979 409 85) (pt 46980 430 72);
 Path (pt 46886 402 599) (pt 46887 405 247) (pt 46977 409 84) (pt 46978 426 199);
 Path (pt 46884 402 598) (pt 46885 405 246) (pt 46975 409 83) (pt 46976 419 1040);
 Path (pt 46882 402 597) (pt 46883 405 245) (pt 46973 409 82) (pt 46974 418 129);
 Path (pt 46880 402 596) (pt 46881 405 244) (pt 46971 409 81) (pt 46972 416 438);
 Path (pt 46878 402 595) (pt 46879 405 243) (pt 46969 409 80) (pt 46970 415 50);
 Path (pt 46876 402 594) (pt 46877 405 242) (pt 46968 409 79) (pt 46968 409 79)].
Definition p1:=Route (pt 47218 430 4) (pt 47219 505 512) [
 Path (pt 47066 419 967) (pt 47067 426 130) (pt 47158 430 3) (pt 47159 475 120);
 Path (pt 47064 419 966) (pt 47065 426 129) (pt 47156 430 2) (pt 47157 473 292);
 Path (pt 47062 419 965) (pt 47063 426 128) (pt 47154 430 1) (pt 47155 470 789);
 Path (pt 47059 419 964) (pt 47061 426 127) (pt 47152 430 0) (pt 47153 466 713);
 Path (pt 47057 419 963) (pt 47058 426 126) (pt 47149 429 105) (pt 47151 465 67);
 Path (pt 47055 419 962) (pt 47056 426 125) (pt 47147 429 104) (pt 47148 463 72);
 Path (pt 47053 419 961) (pt 47054 426 124) (pt 47145 429 103) (pt 47146 458 213);
 Path (pt 47051 419 960) (pt 47052 426 123) (pt 47143 429 102) (pt 47144 456 585);
 Path (pt 47049 419 959) (pt 47050 426 122) (pt 47141 429 101) (pt 47142 454 484);
 Path (pt 47047 419 958) (pt 47048 426 121) (pt 47139 429 100) (pt 47140 452 672);
 Path (pt 47045 419 957) (pt 47046 426 120) (pt 47137 429 99) (pt 47138 451 639);
 Path (pt 47043 419 956) (pt 47044 426 119) (pt 47135 429 98) (pt 47136 450 102);
 Path (pt 47041 419 955) (pt 47042 426 118) (pt 47133 429 97) (pt 47134 446 293);
 Path (pt 47039 419 954) (pt 47040 426 117) (pt 47131 429 96) (pt 47132 442 618);
 Path (pt 47037 419 953) (pt 47038 426 116) (pt 47129 429 95) (pt 47130 440 75);
 Path (pt 47035 419 952) (pt 47036 426 115) (pt 47127 429 94) (pt 47128 436 357);
 Path (pt 47033 419 951) (pt 47034 426 114) (pt 47125 429 93) (pt 47126 433 48);
 Path (pt 47031 419 950) (pt 47032 426 113) (pt 47124 429 92) (pt 47124 429 92)] [
 Path (pt 47121 503 794) (pt 47123 504 539) (pt 47213 623 65) (pt 47214 643 381);
 Path (pt 47119 503 837) (pt 47120 504 581) (pt 47211 623 28) (pt 47212 642 471);
 Path (pt 47117 503 880) (pt 47118 504 623) (pt 47209 622 513) (pt 47210 641 281);
 Path (pt 47115 504 167) (pt 47116 504 665) (pt 47207 622 476) (pt 47208 624 1084);
 Path (pt 47113 419 990) (pt 47114 426 153) (pt 47204 430 27) (pt 47205 486 183);
 Path (pt 47111 419 989) (pt 47112 426 152) (pt 47202 430 26) (pt 47203 484 29);
 Path (pt 47109 419 988) (pt 47110 426 151) (pt 47200 430 25) (pt 47201 482 629);
 Path (pt 47107 419 987) (pt 47108 426 150) (pt 47198 430 24) (pt 47199 481 747);
 Path (pt 47105 419 986) (pt 47106 426 149) (pt 47196 430 23) (pt 47197 478 26);
 Path (pt 47103 419 985) (pt 47104 426 148) (pt 47194 430 22) (pt 47195 475 121);
 Path (pt 47101 419 984) (pt 47102 426 147) (pt 47192 430 21) (pt 47193 473 293);
 Path (pt 47099 419 983) (pt 47100 426 146) (pt 47190 430 20) (pt 47191 470 790);
 Path (pt 47097 419 982) (pt 47098 426 145) (pt 47188 430 19) (pt 47189 466 714);
 Path (pt 47095 419 981) (pt 47096 426 144) (pt 47186 430 18) (pt 47187 465 68);
 Path (pt 47093 419 980) (pt 47094 426 143) (pt 47184 430 17) (pt 47185 463 73);
 Path (pt 47090 419 979) (pt 47092 426 142) (pt 47182 430 16) (pt 47183 458 214);
 Path (pt 47088 419 978) (pt 47089 426 141) (pt 47180 430 15) (pt 47181 456 586);
 Path (pt 47086 419 977) (pt 47087 426 140) (pt 47178 430 14) (pt 47179 454 485);
 Path (pt 47084 419 976) (pt 47085 426 139) (pt 47176 430 13) (pt 47177 452 673);
 Path (pt 47082 419 975) (pt 47083 426 138) (pt 47173 430 12) (pt 47174 451 640);
 Path (pt 47080 419 974) (pt 47081 426 137) (pt 47171 430 11) (pt 47172 450 103);
 Path (pt 47078 419 973) (pt 47079 426 136) (pt 47169 430 10) (pt 47170 446 294);
 Path (pt 47076 419 972) (pt 47077 426 135) (pt 47167 430 9) (pt 47168 442 619);
 Path (pt 47074 419 971) (pt 47075 426 134) (pt 47165 430 8) (pt 47166 440 76);
 Path (pt 47072 419 970) (pt 47073 426 133) (pt 47163 430 7) (pt 47164 436 358);
 Path (pt 47070 419 969) (pt 47071 426 132) (pt 47161 430 6) (pt 47162 433 49);
 Path (pt 47068 419 968) (pt 47069 426 131) (pt 47160 430 5) (pt 47160 430 5)].
Definition p2:=Route (pt 47412 450 35) (pt 47413 505 513) [
 Path (pt 47259 442 546) (pt 47260 446 225) (pt 47352 450 34) (pt 47353 487 217);
 Path (pt 47257 442 545) (pt 47258 446 224) (pt 47349 450 33) (pt 47350 486 179);
 Path (pt 47255 442 544) (pt 47256 446 223) (pt 47347 450 32) (pt 47348 484 25);
 Path (pt 47253 442 543) (pt 47254 446 222) (pt 47345 450 31) (pt 47346 482 625);
 Path (pt 47251 442 542) (pt 47252 446 221) (pt 47343 450 30) (pt 47344 481 743);
 Path (pt 47247 442 541) (pt 47248 446 220) (pt 47341 450 29) (pt 47342 478 22);
 Path (pt 47245 442 540) (pt 47246 446 219) (pt 47338 450 28) (pt 47339 475 116);
 Path (pt 47243 442 539) (pt 47244 446 218) (pt 47336 450 27) (pt 47337 473 288);
 Path (pt 47241 442 538) (pt 47242 446 217) (pt 47334 450 26) (pt 47335 470 785);
 Path (pt 47239 442 537) (pt 47240 446 216) (pt 47332 450 25) (pt 47333 466 709);
 Path (pt 47237 442 536) (pt 47238 446 215) (pt 47330 450 24) (pt 47331 465 63);
 Path (pt 47235 442 535) (pt 47236 446 214) (pt 47328 450 23) (pt 47329 463 68);
 Path (pt 47233 442 534) (pt 47234 446 213) (pt 47326 450 22) (pt 47327 458 209);
 Path (pt 47231 442 533) (pt 47232 446 212) (pt 47324 450 21) (pt 47325 456 581);
 Path (pt 47229 442 532) (pt 47230 446 211) (pt 47322 450 20) (pt 47323 454 480);
 Path (pt 47227 442 531) (pt 47228 446 210) (pt 47320 450 19) (pt 47321 452 668);
 Path (pt 47225 442 530) (pt 47226 446 209) (pt 47318 450 18) (pt 47319 451 634);
 Path (pt 47223 442 529) (pt 47224 446 208) (pt 47317 450 17) (pt 47317 450 17)] [
 Path (pt 47315 503 795) (pt 47316 504 540) (pt 47407 623 66) (pt 47408 643 382);
 Path (pt 47313 503 838) (pt 47314 504 582) (pt 47405 623 29) (pt 47406 642 472);
 Path (pt 47310 503 881) (pt 47311 504 624) (pt 47403 622 514) (pt 47404 641 282);
 Path (pt 47308 504 168) (pt 47309 504 666) (pt 47401 622 477) (pt 47402 624 1085);
 Path (pt 47306 442 569) (pt 47307 446 248) (pt 47399 450 58) (pt 47400 502 845);
 Path (pt 47304 442 568) (pt 47305 446 247) (pt 47396 450 57) (pt 47398 502 278);
 Path (pt 47302 442 567) (pt 47303 446 246) (pt 47394 450 56) (pt 47395 501 557);
 Path (pt 47300 442 566) (pt 47301 446 245) (pt 47392 450 55) (pt 47393 501 147);
 Path (pt 47298 442 565) (pt 47299 446 244) (pt 47390 450 54) (pt 47391 493 58);
 Path (pt 47296 442 564) (pt 47297 446 243) (pt 47388 450 53) (pt 47389 487 218);
 Path (pt 47294 442 563) (pt 47295 446 242) (pt 47386 450 52) (pt 47387 486 180);
 Path (pt 47292 442 562) (pt 47293 446 241) (pt 47384 450 51) (pt 47385 484 26);
 Path (pt 47290 442 561) (pt 47291 446 240) (pt 47382 450 50) (pt 47383 482 626);
 Path (pt 47288 442 560) (pt 47289 446 239) (pt 47380 450 49) (pt 47381 481 744);
 Path (pt 47286 442 559) (pt 47287 446 238) (pt 47378 450 48) (pt 47379 478 23);
 Path (pt 47284 442 558) (pt 47285 446 237) (pt 47376 450 47) (pt 47377 475 117);
 Path (pt 47282 442 557) (pt 47283 446 236) (pt 47374 450 46) (pt 47375 473 289);
 Path (pt 47279 442 556) (pt 47280 446 235) (pt 47372 450 45) (pt 47373 470 786);
 Path (pt 47277 442 555) (pt 47278 446 234) (pt 47370 450 44) (pt 47371 466 710);
 Path (pt 47275 442 554) (pt 47276 446 233) (pt 47368 450 43) (pt 47369 465 64);
 Path (pt 47273 442 553) (pt 47274 446 232) (pt 47365 450 42) (pt 47367 463 69);
 Path (pt 47271 442 552) (pt 47272 446 231) (pt 47363 450 41) (pt 47364 458 210);
 Path (pt 47269 442 551) (pt 47270 446 230) (pt 47361 450 40) (pt 47362 456 582);
 Path (pt 47267 442 550) (pt 47268 446 229) (pt 47359 450 39) (pt 47360 454 481);
 Path (pt 47265 442 549) (pt 47266 446 228) (pt 47357 450 38) (pt 47358 452 669);
 Path (pt 47263 442 548) (pt 47264 446 227) (pt 47355 450 37) (pt 47356 451 635);
 Path (pt 47261 442 547) (pt 47262 446 226) (pt 47354 450 36) (pt 47354 450 36)].
Definition pages:=map Z.to_nat [402;405;409;415;416;418;419;426;429;430;433;436;440;442;446;450;451;452;454;456;458;463;465;466;470;473;475;478;481;482;484;486;487;493;501;502;503;504;505;508;622;623;624;641;642;643;644].
Definition select u:=nth u [p0;p1;p2] p0.
Definition source7 u:=t (NpcDeepLdIqPrf.arg (NpcDeepStaTlbPrfPort.lane u)) 165 151.
Definition byp u:=NpcDeepLdIqPrf.byp (NpcDeepStaTlbPrfPort.lane u).
Definition outp u:=NpcDeepLdIqPrf.src (NpcDeepStaTlbPrfPort.lane u).
Definition ok f u:=test f (source7 u) (byp u) (outp u) (select u).
Local Definition bitmap := Eval vm_compute in map (fun i=>existsb (Nat.eqb i) pages) (seq 0 651).
Local Lemma checked_bitmap: let f:=ResultCheck.cache bitmap in
 forallb (fun u=>ok f u) (seq 0 3)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma stages_ext (f g:ResultCheck.lookup_fn) s cs ps :
 (forall a b,f a b=g a b) ->
 CsrPathBypassCache.stages f s cs ps=CsrPathBypassCache.stages g s cs ps.
Proof.
 intros H. revert ps. induction cs as [|c cs IH];intros [|p ps];try reflexivity.
 cbn [CsrPathBypassCache.stages]. rewrite IH.
 unfold CsrPathBypassCache.test,CsrPathBypassCache.combine,CsrPathBypassCache.at_pin,HumaDutGprPermitPins.GprPermitFast.drives_b.
 destruct ps;now rewrite !H.
Qed.
Local Lemma ok_ext (f g:ResultCheck.lookup_fn) u :
 (forall a b,f a b=g a b) -> ok f u=ok g u.
Proof.
 intros H. unfold ok,test,ResultCheck.drives_b. now rewrite !(stages_ext f g _ _ _ H),!H.
Qed.
Local Lemma grid_ext (f g:ResultCheck.lookup_fn) ns :
 (forall a b,f a b=g a b) ->
 forallb (fun u=>ok f u) ns =
 forallb (fun u=>ok g u) ns.
Proof.
 intros H. induction ns as [|u ns IH];[reflexivity|].
 cbn [forallb]. now rewrite !(ok_ext f g _ H),IH.
Qed.
Lemma checked: let f:=WbRobMask.cache NpcDeepLdIqForwardPins.pages in
 forallb (fun u=>ok f u) (seq 0 3)=true.
Proof.
 cbv zeta. rewrite (grid_ext _ (ResultCheck.cache bitmap)).
 - exact checked_bitmap.
 - intros a i. rewrite WbRobMask.cache_ok,ResultCheck.cache_ok. reflexivity.
Qed.
End NpcDeepStaTlbBypass.
