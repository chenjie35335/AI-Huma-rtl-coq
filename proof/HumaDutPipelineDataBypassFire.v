From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck HumaDutResult HumaDutReclaim HumaDutReadRoute
 HumaDutTrace.

From Huma Require Import HumaDutStqWrite HumaDutPtwNextDWrite.

From Huma Require Import HumaDutNpcDeepStaTlbWrite HumaDutStq.

From Huma Require Import HumaDutNpcDeepStaTlbRows HumaDutNpcDeepStaTlbMemory HumaDutNpcDeepStaTlbSource HumaDutNpcDeepStaTlbResident HumaDutNpcDeepLoadTlbResident HumaDutSelect HumaDutStore HumaNative.
From Huma Require Import HumaDutPack HumaDutGuard HumaDutPipelineDataCompare HumaDutPipelineDataForm HumaDutWalkNextBarePhase HumaDutPtwNext HumaDutPc.
From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck.
From Huma Require Import HumaDutPtwNextDPaths.
From Huma Require Import HumaDutPtwNextDChoice HumaDutPtwNextDSolve.
From Huma Require Import HumaDutPtwNextDChain HumaDutNpcDeepStaTlbPath HumaDutNpcDeepStaTlbChainPpn HumaDutNpcDeepStaTlbSource HumaDutPipelineDataPath.
From Huma Require Import HumaDutLoadCore HumaDutPc HumaDutReadRoute HumaDutPtwNextDirect HumaDutPtwNextHit HumaDutNpcDeepLoadTlbPort HumaDutMatchDiagTrace HumaDutStqWrite HumaDutResultCheck HumaDutPipelineDataRelay.
From Huma Require Import HumaDutPipelineDataTag.
From Huma Require Import HumaDutPipelineDataBit HumaDutNpcDeepStaTlbWrite HumaDutPtwNextDWrite HumaDutStq.
From Huma Require Import HumaDutPipelineDataMatch HumaDutPipelineDataHeight HumaDutPipelineDataChain HumaDutPtwNextDport HumaDutPtwNextDFlow HumaDutNpcDeepLoadTlbChannel.
From Huma Require Import HumaDutPipelineDataVerified HumaDutPipelineDataBypassConsumed.
From Huma Require Import HumaDutNpcDeepLoadTlbAlive HumaDutNpcDeepStaTlbAlive HumaDutNpcDeepStaTlbLdGate HumaDutNpcDeepStaTlbCompete.
Module PipelineDataBypassFire.
Import PtwDrobCheck PtwDPaths PtwDChoice PtwDChain PtwDSolve ArbBus.
Record links:=Row { fire:link; succ:link; fail:link; req:link; go1:link; bad1:link; cover1:link; ok:link; pf:link; hi:link; lo:link; off:link; canon:link; hit:link }.
Definition nilL:=L 0 0 0.
Definition row i:=nth i [
Row (L 15497 792 297) (L 95947 791 187) (L 95949 791 189) (L 95948 541 337) (L 95943 788 507) (L 95945 788 508) (L 95941 565 129) (L 95942 788 67) (L 95944 788 68) (L 288326 788 12) (L 288479 788 11) (L 90571 565 128) (L 90572 568 580) (L 90573 577 510);
  Row (L 69711 792 502) (L 95965 791 521) (L 95967 791 523) (L 95966 541 698) (L 95962 789 253) (L 95964 789 254) (L 95960 566 104) (L 95961 788 234) (L 95963 788 235) (L 287035 788 49) (L 287188 788 48) (L 91119 566 103) (L 91120 568 809) (L 91121 766 605);
  Row (L 110138 792 635) (L 95984 791 847) (L 95986 791 849) (L 95985 542 281) (L 95981 790 211) (L 95983 790 212) (L 95979 566 518) (L 95980 788 367) (L 95982 788 368) (L 286477 788 55) (L 286630 788 54) (L 91660 566 517) (L 91661 569 34) (L 91662 786 62);
  Row (L 154349 794 860) (L 96003 794 807) (L 96005 794 809) (L 96004 542 640) (L 96000 794 756) (L 96002 794 757) (L 95998 566 932) (L 95999 794 738) (L 96001 794 739) (L 285859 794 721) (L 286010 794 720) (L 92189 566 931) (L 92190 569 233) (L 92191 787 773);
  Row (L 189260 801 448) (L 96045 801 396) (L 96048 801 397) (L 96046 518 212) (L 96044 801 379) (L 96047 801 380) (L 96046 518 212) (L 96044 801 379) (L 96047 801 380) (L 285276 801 363) (L 285421 801 362) (L 92735 514 280) (L 92736 520 364) (L 92737 796 205);
  Row (L 203177 805 273) (L 96061 805 155) (L 96064 805 156) (L 96062 518 301) (L 96060 805 135) (L 96063 805 136) (L 96062 518 301) (L 96060 805 135) (L 96063 805 136) (L 284745 805 112) (L 284896 805 111) (L 93270 515 1) (L 93271 520 430) (L 93272 802 402);
  Row (L 207992 807 421) (L 96078 807 392) (L 96081 807 393) (L 96079 518 390) (L 96077 807 373) (L 96080 807 374) (L 96079 518 390) (L 96077 807 373) (L 96080 807 374) (L 284241 807 353) (L 284381 807 352) (L 94007 516 1) (L 94008 520 496) (L 94009 806 672)] (Row nilL nilL nilL nilL nilL nilL nilL nilL nilL nilL nilL nilL nilL nilL ).
Definition tree i (b:bool):=nth (2*i+if b then 0 else 1)%nat [
(Mux (L 288326 788 12) 1 (full (L 90571 565 128) 1) (Live (Zero 1)) (Live (Wire 1 (full (L 288478 787 914) 1))) Stop
    (Mux (L 288478 787 914) 1 (full (L 90571 565 128) 1) (Free (L 370836 3 1664)) (Live (Wire 1 (full (L 288477 787 867) 1))) Stop
      (Mux (L 288477 787 867) 1 (full (L 90572 568 580) 1) One (Live (Wire 1 (ReadZero.t (L 288351 787 822) 2 1))) Stop (NpcDeepLoadTlbAlive.tree 0%nat))));
  (Mux (L 288479 788 11) 1 (full (L 90571 565 128) 1) One (Live (Wire 1 (full (L 288460 787 913) 1))) Stop
    (Mux (L 288460 787 913) 1 (full (L 90571 565 128) 1) (Free (L 370826 3 1654)) (Live (Wire 1 (full (L 288459 787 866) 1))) Stop
      (Mux (L 288459 787 866) 1 (full (L 90572 568 580) 1) (Live (Zero 1)) (Live (Wire 1 (ReadZero.t (L 288351 787 822) 2 0))) Stop (NpcDeepLoadTlbAlive.tree 0%nat))));
  (Mux (L 287035 788 49) 1 (full (L 91119 566 103) 1) (Live (Zero 1)) (Live (Wire 1 (full (L 287187 787 948) 1))) Stop
    (Mux (L 287187 787 948) 1 (full (L 91119 566 103) 1) (Free (L 370227 3 1055)) (Live (Wire 1 (full (L 287185 787 901) 1))) Stop
      (Mux (L 287185 787 901) 1 (full (L 91120 568 809) 1) One (Live (Wire 1 (ReadZero.t (L 287060 787 855) 2 1))) Stop (NpcDeepLoadTlbAlive.tree 1%nat))));
  (Mux (L 287188 788 48) 1 (full (L 91119 566 103) 1) One (Live (Wire 1 (full (L 287170 787 947) 1))) Stop
    (Mux (L 287170 787 947) 1 (full (L 91119 566 103) 1) (Free (L 370219 3 1047)) (Live (Wire 1 (full (L 287169 787 900) 1))) Stop
      (Mux (L 287169 787 900) 1 (full (L 91120 568 809) 1) (Live (Zero 1)) (Live (Wire 1 (ReadZero.t (L 287060 787 855) 2 0))) Stop (NpcDeepLoadTlbAlive.tree 1%nat))));
  (Mux (L 286477 788 55) 1 (full (L 91660 566 517) 1) (Live (Zero 1)) (Live (Wire 1 (full (L 286629 788 2) 1))) Stop
    (Mux (L 286629 788 2) 1 (full (L 91660 566 517) 1) (Free (L 369947 3 775)) (Live (Wire 1 (full (L 286628 787 904) 1))) Stop
      (Mux (L 286628 787 904) 1 (full (L 91661 569 34) 1) One (Live (Wire 1 (ReadZero.t (L 286501 787 857) 2 1))) Stop (NpcDeepLoadTlbAlive.tree 2%nat))));
  (Mux (L 286630 788 54) 1 (full (L 91660 566 517) 1) One (Live (Wire 1 (full (L 286612 788 1) 1))) Stop
    (Mux (L 286612 788 1) 1 (full (L 91660 566 517) 1) (Free (L 369938 3 766)) (Live (Wire 1 (full (L 286611 787 903) 1))) Stop
      (Mux (L 286611 787 903) 1 (full (L 91661 569 34) 1) (Live (Zero 1)) (Live (Wire 1 (ReadZero.t (L 286501 787 857) 2 0))) Stop (NpcDeepLoadTlbAlive.tree 2%nat))));
  (Mux (L 285859 794 721) 1 (full (L 92189 566 931) 1) (Live (Zero 1)) (Live (Wire 1 (full (L 286009 794 703) 1))) Stop
    (Mux (L 286009 794 703) 1 (full (L 92189 566 931) 1) (Free (L 369648 3 476)) (Live (Wire 1 (full (L 286007 794 489) 1))) Stop
      (Mux (L 286007 794 489) 1 (full (L 92190 569 233) 1) One (Live (Wire 1 (ReadZero.t (L 285883 794 267) 2 1))) Stop (NpcDeepLoadTlbAlive.tree 3%nat))));
  (Mux (L 286010 794 720) 1 (full (L 92189 566 931) 1) One (Live (Wire 1 (full (L 285992 794 702) 1))) Stop
    (Mux (L 285992 794 702) 1 (full (L 92189 566 931) 1) (Free (L 369640 3 468)) (Live (Wire 1 (full (L 285991 794 488) 1))) Stop
      (Mux (L 285991 794 488) 1 (full (L 92190 569 233) 1) (Live (Zero 1)) (Live (Wire 1 (ReadZero.t (L 285883 794 267) 2 0))) Stop (NpcDeepLoadTlbAlive.tree 3%nat))));
  (Mux (L 285276 801 363) 1 (full (L 92735 514 280) 1) (Live (Zero 1)) (Live (Wire 1 (full (L 285420 801 220) 1))) Stop
    (Mux (L 285420 801 220) 1 (full (L 92735 514 280) 1) (Free (L 369389 3 217)) (Live (Wire 1 (full (L 285419 801 14) 1))) Stop
      (Mux (L 285419 801 14) 1 (full (L 92736 520 364) 1) One (Live (Wire 1 (ReadZero.t (L 285299 800 1001) 2 1))) Stop (NpcDeepStaTlbAlive.tree 0%nat))));
  (Mux (L 285421 801 362) 1 (full (L 92735 514 280) 1) One (Live (Wire 1 (full (L 285403 801 219) 1))) Stop
    (Mux (L 285403 801 219) 1 (full (L 92735 514 280) 1) (Free (L 369381 3 209)) (Live (Wire 1 (full (L 285402 801 13) 1))) Stop
      (Mux (L 285402 801 13) 1 (full (L 92736 520 364) 1) (Live (Zero 1)) (Live (Wire 1 (ReadZero.t (L 285299 800 1001) 2 0))) Stop (NpcDeepStaTlbAlive.tree 0%nat))));
  (Mux (L 284745 805 112) 1 (full (L 93270 515 1) 1) (Live (Zero 1)) (Live (Wire 1 (full (L 284895 805 87) 1))) Stop
    (Mux (L 284895 805 87) 1 (full (L 93270 515 1) 1) (Free (L 369125 2 2252)) (Live (Wire 1 (full (L 284894 805 57) 1))) Stop
      (Mux (L 284894 805 57) 1 (full (L 93271 520 430) 1) One (Live (Wire 1 (ReadZero.t (L 284771 805 19) 2 1))) Stop (NpcDeepStaTlbAlive.tree 1%nat))));
  (Mux (L 284896 805 111) 1 (full (L 93270 515 1) 1) One (Live (Wire 1 (full (L 284878 805 86) 1))) Stop
    (Mux (L 284878 805 86) 1 (full (L 93270 515 1) 1) (Free (L 369116 2 2243)) (Live (Wire 1 (full (L 284877 805 56) 1))) Stop
      (Mux (L 284877 805 56) 1 (full (L 93271 520 430) 1) (Live (Zero 1)) (Live (Wire 1 (ReadZero.t (L 284771 805 19) 2 0))) Stop (NpcDeepStaTlbAlive.tree 1%nat))));
  (Mux (L 284241 807 353) 1 (full (L 94007 516 1) 1) (Live (Zero 1)) (Live (Wire 1 (full (L 284380 807 333) 1))) Stop
    (Mux (L 284380 807 333) 1 (full (L 94007 516 1) 1) (Free (L 368858 2 1985)) (Live (Wire 1 (full (L 284379 807 312) 1))) Stop
      (Mux (L 284379 807 312) 1 (full (L 94008 520 496) 1) One (Live (Wire 1 (ReadZero.t (L 284264 807 290) 2 1))) Stop (NpcDeepStaTlbAlive.tree 2%nat))));
  (Mux (L 284381 807 352) 1 (full (L 94007 516 1) 1) One (Live (Wire 1 (full (L 284364 807 332) 1))) Stop
    (Mux (L 284364 807 332) 1 (full (L 94007 516 1) 1) (Free (L 368850 2 1977)) (Live (Wire 1 (full (L 284363 807 311) 1))) Stop
      (Mux (L 284363 807 311) 1 (full (L 94008 520 496) 1) (Live (Zero 1)) (Live (Wire 1 (ReadZero.t (L 284264 807 290) 2 0))) Stop (NpcDeepStaTlbAlive.tree 2%nat))))] Stop.
Definition ps:=map Z.to_nat [514;515;516;518;520;541;542;565;566;568;569;577;766;786;787;788;789;790;791;792;794;796;800;801;802;805;806;807] ++ PtwDChain.pages ++ NpcDeepLoadTlbAlive.pages ++ NpcDeepStaTlbAlive.pages.
Definition signals i:=let r:=row i in [(id(off r),0);(id(canon r),0);(id(hit r),0)].
Definition route i:=nth i PtwDChain.table stage0.
Definition check1 f g i p:=let q:=route i in check f g (consumed q) [(p,true)] (Some(snd(dest q),0)).
Definition fs i:facts:=((PipelineDataRelay.matched i,0),false)::map (fun p=>(p,false)) (signals i).
Definition check2 f g i b:=check f g (tree i b) (fs i) (Some(id ((if b then hi else lo) (row i)),0)).
Definition verify f g i:=forallb (check1 f g i) (signals i) && check2 f g i true && check2 f g i false.
Lemma checked:forallb (verify (cache cells ps) (cache inputs [2;3]%nat)) (seq 0 7)=true.
Proof. vm_compute;reflexivity. Qed.
End PipelineDataBypassFire.
