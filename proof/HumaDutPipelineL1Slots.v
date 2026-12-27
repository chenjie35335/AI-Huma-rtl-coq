From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExLoadMux.

From Huma Require Import HumaDutPipelineL1Bus HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutResultCheck HumaDutShiftCheck.
Module PipelineL1Slots.
Import PipelineL1Bus NpcDeepLdIqLsuStage.
Definition tree0:bus:=(Sel (L 282340 539 857) (L 95881 538 286) (Cat (Cat (Cat (Lit 2 3) (Wire 1 (ExLoadMux.direct (L 95939 109 529) 1))) (Cat (Wire 6 (ExLoadMux.direct (L 247228 856 718) 6)) (Wire 32 (t (L 95837 104 1001) 185 103)))) (Cat (Cat (Wire 3 (t (L 95837 104 1001) 185 135)) (Wire 7 (t (L 95837 104 1001) 185 28))) (Cat (Wire 34 (t (L 95837 104 1001) 185 69)) (Wire 1 (t (L 95837 104 1001) 185 67)))))
 (Sel (L 282341 528 132) (L 95879 526 265) (Cat (Cat (Cat (Lit 2 3) (Wire 1 (ExLoadMux.direct (L 95936 109 528) 1))) (Cat (Wire 6 (ExLoadMux.direct (L 247227 856 717) 6)) (Wire 32 (t (L 95831 104 1000) 185 103)))) (Cat (Cat (Wire 3 (t (L 95831 104 1000) 185 135)) (Wire 7 (t (L 95831 104 1000) 185 28))) (Cat (Wire 34 (t (L 95831 104 1000) 185 69)) (Wire 1 (t (L 95831 104 1000) 185 67)))))
 (Sel (L 282342 521 642) (L 95877 520 223) (Cat (Cat (Cat (Lit 2 3) (Wire 1 (ExLoadMux.direct (L 95933 109 527) 1))) (Cat (Wire 6 (ExLoadMux.direct (L 247226 856 716) 6)) (Wire 32 (t (L 95824 104 999) 185 103)))) (Cat (Cat (Wire 3 (t (L 95824 104 999) 185 135)) (Wire 7 (t (L 95824 104 999) 185 28))) (Cat (Wire 34 (t (L 95824 104 999) 185 69)) (Wire 1 (t (L 95824 104 999) 185 67)))))
 (Sel (L 282343 512 101) (L 95875 510 1152) (Cat (Cat (Cat (Lit 2 3) (Wire 1 (ExLoadMux.direct (L 95929 109 526) 1))) (Cat (Wire 6 (ExLoadMux.direct (L 247225 856 715) 6)) (Wire 32 (t (L 95818 104 998) 185 103)))) (Cat (Cat (Wire 3 (t (L 95818 104 998) 185 135)) (Wire 7 (t (L 95818 104 998) 185 28))) (Cat (Wire 34 (t (L 95818 104 998) 185 69)) (Wire 1 (t (L 95818 104 998) 185 67))))) (Cat
 (Sel (L 282344 505 467) (L 95873 504 497) (Lit 1 1)
 (Sel (L 282348 504 501) (L 95871 503 746) (Lit 1 1)
 (Sel (L 282351 503 750) (L 95869 502 853) (Lit 1 1)
 (Sel (L 282354 502 286) (L 95866 501 561) (Lit 1 1) (Lit 1 0))))) (Cat (Cat (Lit 1 0)
 (Sel (L 282345 505 468) (L 95873 504 497) (Cat (Cat (Lit 1 1) (Wire 6 (ExLoadMux.direct (L 236400 849 428) 6))) (Cat (Cat (Wire 32 (ExLoadMux.direct (L 56584 8 12) 32)) (Wire 3 (ExLoadMux.direct (L 236395 849 423) 3))) (Cat (Wire 6 (ExLoadMux.direct (L 236411 849 439) 6)) (Wire 1 (ExLoadMux.direct (L 236410 849 438) 1)))))
 (Sel (L 282349 504 502) (L 95871 503 746) (Cat (Cat (Lit 1 1) (Wire 6 (ExLoadMux.direct (L 236371 849 399) 6))) (Cat (Cat (Wire 32 (ExLoadMux.direct (L 56582 7 1166) 32)) (Wire 3 (ExLoadMux.direct (L 236366 849 394) 3))) (Cat (Wire 6 (ExLoadMux.direct (L 236382 849 410) 6)) (Wire 1 (ExLoadMux.direct (L 236381 849 409) 1)))))
 (Sel (L 282352 503 751) (L 95869 502 853) (Cat (Cat (Lit 1 1) (Wire 6 (ExLoadMux.direct (L 236342 849 370) 6))) (Cat (Cat (Wire 32 (ExLoadMux.direct (L 56581 7 972) 32)) (Wire 3 (ExLoadMux.direct (L 236337 849 365) 3))) (Cat (Wire 6 (ExLoadMux.direct (L 236353 849 381) 6)) (Wire 1 (ExLoadMux.direct (L 236352 849 380) 1)))))
 (Sel (L 282356 502 287) (L 95866 501 561) (Cat (Cat (Lit 1 1) (Wire 6 (ExLoadMux.direct (L 236313 849 341) 6))) (Cat (Cat (Wire 32 (ExLoadMux.direct (L 56579 7 778) 32)) (Wire 3 (ExLoadMux.direct (L 236308 849 336) 3))) (Cat (Wire 6 (ExLoadMux.direct (L 236324 849 352) 6)) (Wire 1 (ExLoadMux.direct (L 236323 849 351) 1))))) (Lit 49 0)))))) (Cat (Lit 34 0)
 (Sel (L 282346 505 469) (L 95873 504 497) (Wire 1 (ExLoadMux.direct (L 94067 31 36) 1))
 (Sel (L 282350 504 503) (L 95871 503 746) (Wire 1 (ExLoadMux.direct (L 94065 31 35) 1))
 (Sel (L 282353 503 752) (L 95869 502 853) (Wire 1 (ExLoadMux.direct (L 94063 31 34) 1))
 (Sel (L 282357 502 288) (L 95866 501 561) (Wire 1 (ExLoadMux.direct (L 94061 31 33) 1)) (Lit 1 0)))))))))))).
Definition tree1:bus:=(Sel (L 282322 539 858) (L 95900 538 287) (Cat (Cat (Cat (Lit 2 3) (Wire 1 (ExLoadMux.direct (L 95939 109 529) 1))) (Cat (Wire 6 (ExLoadMux.direct (L 247228 856 718) 6)) (Wire 32 (t (L 95837 104 1001) 185 103)))) (Cat (Cat (Wire 3 (t (L 95837 104 1001) 185 135)) (Wire 7 (t (L 95837 104 1001) 185 28))) (Cat (Wire 34 (t (L 95837 104 1001) 185 69)) (Wire 1 (t (L 95837 104 1001) 185 67)))))
 (Sel (L 282323 528 133) (L 95898 526 266) (Cat (Cat (Cat (Lit 2 3) (Wire 1 (ExLoadMux.direct (L 95936 109 528) 1))) (Cat (Wire 6 (ExLoadMux.direct (L 247227 856 717) 6)) (Wire 32 (t (L 95831 104 1000) 185 103)))) (Cat (Cat (Wire 3 (t (L 95831 104 1000) 185 135)) (Wire 7 (t (L 95831 104 1000) 185 28))) (Cat (Wire 34 (t (L 95831 104 1000) 185 69)) (Wire 1 (t (L 95831 104 1000) 185 67)))))
 (Sel (L 282324 521 643) (L 95895 520 224) (Cat (Cat (Cat (Lit 2 3) (Wire 1 (ExLoadMux.direct (L 95933 109 527) 1))) (Cat (Wire 6 (ExLoadMux.direct (L 247226 856 716) 6)) (Wire 32 (t (L 95824 104 999) 185 103)))) (Cat (Cat (Wire 3 (t (L 95824 104 999) 185 135)) (Wire 7 (t (L 95824 104 999) 185 28))) (Cat (Wire 34 (t (L 95824 104 999) 185 69)) (Wire 1 (t (L 95824 104 999) 185 67)))))
 (Sel (L 282326 512 102) (L 95893 510 1153) (Cat (Cat (Cat (Lit 2 3) (Wire 1 (ExLoadMux.direct (L 95929 109 526) 1))) (Cat (Wire 6 (ExLoadMux.direct (L 247225 856 715) 6)) (Wire 32 (t (L 95818 104 998) 185 103)))) (Cat (Cat (Wire 3 (t (L 95818 104 998) 185 135)) (Wire 7 (t (L 95818 104 998) 185 28))) (Cat (Wire 34 (t (L 95818 104 998) 185 69)) (Wire 1 (t (L 95818 104 998) 185 67))))) (Cat
 (Sel (L 282327 505 470) (L 95891 504 498) (Lit 1 1)
 (Sel (L 282330 504 504) (L 95889 503 747) (Lit 1 1)
 (Sel (L 282334 503 753) (L 95887 502 854) (Lit 1 1)
 (Sel (L 282337 502 289) (L 95885 501 562) (Lit 1 1) (Lit 1 0))))) (Cat (Cat (Lit 1 0)
 (Sel (L 282328 505 471) (L 95891 504 498) (Cat (Cat (Lit 1 1) (Wire 6 (ExLoadMux.direct (L 236400 849 428) 6))) (Cat (Cat (Wire 32 (ExLoadMux.direct (L 56584 8 12) 32)) (Wire 3 (ExLoadMux.direct (L 236395 849 423) 3))) (Cat (Wire 6 (ExLoadMux.direct (L 236411 849 439) 6)) (Wire 1 (ExLoadMux.direct (L 236410 849 438) 1)))))
 (Sel (L 282331 504 505) (L 95889 503 747) (Cat (Cat (Lit 1 1) (Wire 6 (ExLoadMux.direct (L 236371 849 399) 6))) (Cat (Cat (Wire 32 (ExLoadMux.direct (L 56582 7 1166) 32)) (Wire 3 (ExLoadMux.direct (L 236366 849 394) 3))) (Cat (Wire 6 (ExLoadMux.direct (L 236382 849 410) 6)) (Wire 1 (ExLoadMux.direct (L 236381 849 409) 1)))))
 (Sel (L 282335 503 754) (L 95887 502 854) (Cat (Cat (Lit 1 1) (Wire 6 (ExLoadMux.direct (L 236342 849 370) 6))) (Cat (Cat (Wire 32 (ExLoadMux.direct (L 56581 7 972) 32)) (Wire 3 (ExLoadMux.direct (L 236337 849 365) 3))) (Cat (Wire 6 (ExLoadMux.direct (L 236353 849 381) 6)) (Wire 1 (ExLoadMux.direct (L 236352 849 380) 1)))))
 (Sel (L 282338 502 290) (L 95885 501 562) (Cat (Cat (Lit 1 1) (Wire 6 (ExLoadMux.direct (L 236313 849 341) 6))) (Cat (Cat (Wire 32 (ExLoadMux.direct (L 56579 7 778) 32)) (Wire 3 (ExLoadMux.direct (L 236308 849 336) 3))) (Cat (Wire 6 (ExLoadMux.direct (L 236324 849 352) 6)) (Wire 1 (ExLoadMux.direct (L 236323 849 351) 1))))) (Lit 49 0)))))) (Cat (Lit 34 0)
 (Sel (L 282329 505 472) (L 95891 504 498) (Wire 1 (ExLoadMux.direct (L 94067 31 36) 1))
 (Sel (L 282333 504 506) (L 95889 503 747) (Wire 1 (ExLoadMux.direct (L 94065 31 35) 1))
 (Sel (L 282336 503 755) (L 95887 502 854) (Wire 1 (ExLoadMux.direct (L 94063 31 34) 1))
 (Sel (L 282339 502 291) (L 95885 501 562) (Wire 1 (ExLoadMux.direct (L 94061 31 33) 1)) (Lit 1 0)))))))))))).
Definition tree2:bus:=(Sel (L 282306 539 859) (L 95917 538 288) (Cat (Cat (Cat (Lit 2 3) (Wire 1 (ExLoadMux.direct (L 95939 109 529) 1))) (Cat (Wire 6 (ExLoadMux.direct (L 247228 856 718) 6)) (Wire 32 (t (L 95837 104 1001) 185 103)))) (Cat (Cat (Wire 3 (t (L 95837 104 1001) 185 135)) (Wire 7 (t (L 95837 104 1001) 185 28))) (Cat (Wire 34 (t (L 95837 104 1001) 185 69)) (Wire 1 (t (L 95837 104 1001) 185 67)))))
 (Sel (L 282307 528 134) (L 95915 526 267) (Cat (Cat (Cat (Lit 2 3) (Wire 1 (ExLoadMux.direct (L 95936 109 528) 1))) (Cat (Wire 6 (ExLoadMux.direct (L 247227 856 717) 6)) (Wire 32 (t (L 95831 104 1000) 185 103)))) (Cat (Cat (Wire 3 (t (L 95831 104 1000) 185 135)) (Wire 7 (t (L 95831 104 1000) 185 28))) (Cat (Wire 34 (t (L 95831 104 1000) 185 69)) (Wire 1 (t (L 95831 104 1000) 185 67)))))
 (Sel (L 282308 521 644) (L 95913 520 225) (Cat (Cat (Cat (Lit 2 3) (Wire 1 (ExLoadMux.direct (L 95933 109 527) 1))) (Cat (Wire 6 (ExLoadMux.direct (L 247226 856 716) 6)) (Wire 32 (t (L 95824 104 999) 185 103)))) (Cat (Cat (Wire 3 (t (L 95824 104 999) 185 135)) (Wire 7 (t (L 95824 104 999) 185 28))) (Cat (Wire 34 (t (L 95824 104 999) 185 69)) (Wire 1 (t (L 95824 104 999) 185 67)))))
 (Sel (L 282309 512 103) (L 95910 510 1154) (Cat (Cat (Cat (Lit 2 3) (Wire 1 (ExLoadMux.direct (L 95929 109 526) 1))) (Cat (Wire 6 (ExLoadMux.direct (L 247225 856 715) 6)) (Wire 32 (t (L 95818 104 998) 185 103)))) (Cat (Cat (Wire 3 (t (L 95818 104 998) 185 135)) (Wire 7 (t (L 95818 104 998) 185 28))) (Cat (Wire 34 (t (L 95818 104 998) 185 69)) (Wire 1 (t (L 95818 104 998) 185 67))))) (Cat
 (Sel (L 282310 505 473) (L 95908 504 499) (Lit 1 1)
 (Sel (L 282313 504 507) (L 95906 503 748) (Lit 1 1)
 (Sel (L 282316 503 756) (L 95904 502 855) (Lit 1 1)
 (Sel (L 282319 502 292) (L 95902 501 563) (Lit 1 1) (Lit 1 0))))) (Cat (Cat (Lit 1 0)
 (Sel (L 282311 505 474) (L 95908 504 499) (Cat (Cat (Lit 1 1) (Wire 6 (ExLoadMux.direct (L 236400 849 428) 6))) (Cat (Cat (Wire 32 (ExLoadMux.direct (L 56584 8 12) 32)) (Wire 3 (ExLoadMux.direct (L 236395 849 423) 3))) (Cat (Wire 6 (ExLoadMux.direct (L 236411 849 439) 6)) (Wire 1 (ExLoadMux.direct (L 236410 849 438) 1)))))
 (Sel (L 282314 504 508) (L 95906 503 748) (Cat (Cat (Lit 1 1) (Wire 6 (ExLoadMux.direct (L 236371 849 399) 6))) (Cat (Cat (Wire 32 (ExLoadMux.direct (L 56582 7 1166) 32)) (Wire 3 (ExLoadMux.direct (L 236366 849 394) 3))) (Cat (Wire 6 (ExLoadMux.direct (L 236382 849 410) 6)) (Wire 1 (ExLoadMux.direct (L 236381 849 409) 1)))))
 (Sel (L 282317 503 757) (L 95904 502 855) (Cat (Cat (Lit 1 1) (Wire 6 (ExLoadMux.direct (L 236342 849 370) 6))) (Cat (Cat (Wire 32 (ExLoadMux.direct (L 56581 7 972) 32)) (Wire 3 (ExLoadMux.direct (L 236337 849 365) 3))) (Cat (Wire 6 (ExLoadMux.direct (L 236353 849 381) 6)) (Wire 1 (ExLoadMux.direct (L 236352 849 380) 1)))))
 (Sel (L 282320 502 293) (L 95902 501 563) (Cat (Cat (Lit 1 1) (Wire 6 (ExLoadMux.direct (L 236313 849 341) 6))) (Cat (Cat (Wire 32 (ExLoadMux.direct (L 56579 7 778) 32)) (Wire 3 (ExLoadMux.direct (L 236308 849 336) 3))) (Cat (Wire 6 (ExLoadMux.direct (L 236324 849 352) 6)) (Wire 1 (ExLoadMux.direct (L 236323 849 351) 1))))) (Lit 49 0)))))) (Cat (Lit 34 0)
 (Sel (L 282312 505 475) (L 95908 504 499) (Wire 1 (ExLoadMux.direct (L 94067 31 36) 1))
 (Sel (L 282315 504 509) (L 95906 503 748) (Wire 1 (ExLoadMux.direct (L 94065 31 35) 1))
 (Sel (L 282318 503 758) (L 95904 502 855) (Wire 1 (ExLoadMux.direct (L 94063 31 34) 1))
 (Sel (L 282321 502 294) (L 95902 501 563) (Wire 1 (ExLoadMux.direct (L 94061 31 33) 1)) (Lit 1 0)))))))))))).
Definition tree3:bus:=(Sel (L 282287 539 860) (L 95938 538 289) (Cat (Cat (Cat (Lit 2 3) (Wire 1 (ExLoadMux.direct (L 95939 109 529) 1))) (Cat (Wire 6 (ExLoadMux.direct (L 247228 856 718) 6)) (Wire 32 (t (L 95837 104 1001) 185 103)))) (Cat (Cat (Wire 3 (t (L 95837 104 1001) 185 135)) (Wire 7 (t (L 95837 104 1001) 185 28))) (Cat (Wire 34 (t (L 95837 104 1001) 185 69)) (Wire 1 (t (L 95837 104 1001) 185 67)))))
 (Sel (L 282288 528 135) (L 95935 526 268) (Cat (Cat (Cat (Lit 2 3) (Wire 1 (ExLoadMux.direct (L 95936 109 528) 1))) (Cat (Wire 6 (ExLoadMux.direct (L 247227 856 717) 6)) (Wire 32 (t (L 95831 104 1000) 185 103)))) (Cat (Cat (Wire 3 (t (L 95831 104 1000) 185 135)) (Wire 7 (t (L 95831 104 1000) 185 28))) (Cat (Wire 34 (t (L 95831 104 1000) 185 69)) (Wire 1 (t (L 95831 104 1000) 185 67)))))
 (Sel (L 282289 521 645) (L 95931 520 226) (Cat (Cat (Cat (Lit 2 3) (Wire 1 (ExLoadMux.direct (L 95933 109 527) 1))) (Cat (Wire 6 (ExLoadMux.direct (L 247226 856 716) 6)) (Wire 32 (t (L 95824 104 999) 185 103)))) (Cat (Cat (Wire 3 (t (L 95824 104 999) 185 135)) (Wire 7 (t (L 95824 104 999) 185 28))) (Cat (Wire 34 (t (L 95824 104 999) 185 69)) (Wire 1 (t (L 95824 104 999) 185 67)))))
 (Sel (L 282290 512 104) (L 95928 510 1155) (Cat (Cat (Cat (Lit 2 3) (Wire 1 (ExLoadMux.direct (L 95929 109 526) 1))) (Cat (Wire 6 (ExLoadMux.direct (L 247225 856 715) 6)) (Wire 32 (t (L 95818 104 998) 185 103)))) (Cat (Cat (Wire 3 (t (L 95818 104 998) 185 135)) (Wire 7 (t (L 95818 104 998) 185 28))) (Cat (Wire 34 (t (L 95818 104 998) 185 69)) (Wire 1 (t (L 95818 104 998) 185 67))))) (Cat
 (Sel (L 282291 505 476) (L 95926 504 500) (Lit 1 1)
 (Sel (L 282295 504 510) (L 95923 503 749) (Lit 1 1)
 (Sel (L 282298 503 759) (L 95921 502 856) (Lit 1 1)
 (Sel (L 282301 502 295) (L 95919 501 564) (Lit 1 1) (Lit 1 0))))) (Cat (Cat (Lit 1 0)
 (Sel (L 282293 505 477) (L 95926 504 500) (Cat (Cat (Lit 1 1) (Wire 6 (ExLoadMux.direct (L 236400 849 428) 6))) (Cat (Cat (Wire 32 (ExLoadMux.direct (L 56584 8 12) 32)) (Wire 3 (ExLoadMux.direct (L 236395 849 423) 3))) (Cat (Wire 6 (ExLoadMux.direct (L 236411 849 439) 6)) (Wire 1 (ExLoadMux.direct (L 236410 849 438) 1)))))
 (Sel (L 282296 504 511) (L 95923 503 749) (Cat (Cat (Lit 1 1) (Wire 6 (ExLoadMux.direct (L 236371 849 399) 6))) (Cat (Cat (Wire 32 (ExLoadMux.direct (L 56582 7 1166) 32)) (Wire 3 (ExLoadMux.direct (L 236366 849 394) 3))) (Cat (Wire 6 (ExLoadMux.direct (L 236382 849 410) 6)) (Wire 1 (ExLoadMux.direct (L 236381 849 409) 1)))))
 (Sel (L 282299 503 760) (L 95921 502 856) (Cat (Cat (Lit 1 1) (Wire 6 (ExLoadMux.direct (L 236342 849 370) 6))) (Cat (Cat (Wire 32 (ExLoadMux.direct (L 56581 7 972) 32)) (Wire 3 (ExLoadMux.direct (L 236337 849 365) 3))) (Cat (Wire 6 (ExLoadMux.direct (L 236353 849 381) 6)) (Wire 1 (ExLoadMux.direct (L 236352 849 380) 1)))))
 (Sel (L 282302 502 296) (L 95919 501 564) (Cat (Cat (Lit 1 1) (Wire 6 (ExLoadMux.direct (L 236313 849 341) 6))) (Cat (Cat (Wire 32 (ExLoadMux.direct (L 56579 7 778) 32)) (Wire 3 (ExLoadMux.direct (L 236308 849 336) 3))) (Cat (Wire 6 (ExLoadMux.direct (L 236324 849 352) 6)) (Wire 1 (ExLoadMux.direct (L 236323 849 351) 1))))) (Lit 49 0)))))) (Cat (Lit 34 0)
 (Sel (L 282294 505 478) (L 95926 504 500) (Wire 1 (ExLoadMux.direct (L 94067 31 36) 1))
 (Sel (L 282297 504 512) (L 95923 503 749) (Wire 1 (ExLoadMux.direct (L 94065 31 35) 1))
 (Sel (L 282300 503 761) (L 95921 502 856) (Wire 1 (ExLoadMux.direct (L 94063 31 34) 1))
 (Sel (L 282305 502 297) (L 95919 501 564) (Wire 1 (ExLoadMux.direct (L 94061 31 33) 1)) (Lit 1 0)))))))))))).
Definition tree i:=nth (i-14)%nat [tree0;tree1;tree2;tree3] tree0.
Definition gs i:=nth (i-14)%nat [
[(L 95881 538 286);(L 95879 526 265);(L 95877 520 223);(L 95875 510 1152);(L 95873 504 497);(L 95871 503 746);(L 95869 502 853);(L 95866 501 561)];
[(L 95900 538 287);(L 95898 526 266);(L 95895 520 224);(L 95893 510 1153);(L 95891 504 498);(L 95889 503 747);(L 95887 502 854);(L 95885 501 562)];
[(L 95917 538 288);(L 95915 526 267);(L 95913 520 225);(L 95910 510 1154);(L 95908 504 499);(L 95906 503 748);(L 95904 502 855);(L 95902 501 563)];
[(L 95938 538 289);(L 95935 526 268);(L 95931 520 226);(L 95928 510 1155);(L 95926 504 500);(L 95923 503 749);(L 95921 502 856);(L 95919 501 564)]] [].

Definition packet j:=if (j<?4)%nat then 236313+29*Z.of_nat j else 247225+Z.of_nat j-4.
Fixpoint choose st (xs:list link) (f:nat->Z) :=
 match xs with
 | []=>0
 | x::r=>if flag st (id x) then f (List.length r) else choose st r f end.
Definition ready i :=
 checked (tree i) /\ width (tree i)=86 /\ expr (tree i)=op (src (line1 i)) /\
 field (tree i) 85 1=Some (fun st=>choose st (gs i) (fun _=>1)) /\
 field (tree i) 77 6=Some (fun st=>choose st (gs i) (fun j=>word st (packet j))).

Fixpoint audit f b := match b with
 | Lit w v=>(0<?w)&&(0<=?v)&&(v<?2^w)
 | Wire w t=>(0<?w)&&ShiftCheck.properb f w t
 | Cat l r=>audit f l&&audit f r&&(0<?width l)&&(0<?width r)&&(width r<?2^32)
 | Sel k c x y=>audit f x&&audit f y&&(0<?width x)&&(width y=?width x)&&
    ShiftCheck.widthb f c 1&&ShiftCheck.drive f k (width x) (VExprCond (op c) (expr x) (expr y)) end.
Lemma correct m b:audit (ResultCheck.cache m) b=true -> checked b.
Proof.
 induction b;cbn [audit checked];rewrite ?andb_true_iff,?Z.ltb_lt,?Z.leb_le,?Z.eqb_eq.
 - tauto.
 - intros [A B];exact (conj A (ShiftCheck.proper_ok _ _ _ B)).
 - tauto.
 - intros [[[[[A B] C] D] E] F]. exact (conj (IHb1 A) (conj (IHb2 B) (conj C
      (conj D (conj (ShiftCheck.width_ok _ _ _ E) (ShiftCheck.drive_ok _ _ _ _ F)))))).
Qed.
Definition pages:=[539;538;109;856;104;528;526;521;520;512;510;505;504;503;502;501;849;8;7;31]%nat.
Definition mask:=Eval vm_compute in map (fun n=>existsb (Nat.eqb n) pages) (seq 0 857).
Lemma cert:forallb (fun i=>audit (ResultCheck.cache mask) (tree i)) (seq 14 4)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma pins i:(14<=i<18)%nat -> ready i.
Proof.
 intro I. split.
 - apply (correct mask). exact (proj1 (forallb_forall _ _) cert i ltac:(apply in_seq;lia)).
 - assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;
    repeat split;reflexivity.
Qed.
End PipelineL1Slots.
