From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutMoveFlow HumaDutMoveLatch HumaDutStateNextFresh HumaDutStateNextInput HumaDutStateNextSource HumaDutTrapLogic HumaDutCsrIrq HumaDutGprPermitPins HumaDutMatchFtqLogic HumaDutNpcDeepFlow HumaDutNpcDeepBundle HumaDutNpcDeepVector.
From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate HumaDutStqFastTypePins HumaDutStqFastTypeQCutPath.
From Huma Require Import HumaDutResultCheck.
Module MoveGate.
Import StqFastTypeQCutPath.
Definition lanes:=[[(L 170326 385%nat 155%nat);(L 170319 132%nat 746%nat);(L 170307 130%nat 482%nat);(L 168011 129%nat 48%nat);(L 168005 123%nat 594%nat);(L 167998 120%nat 287%nat);(L 167997 2%nat 294%nat);(L 256320 863%nat 238%nat);(L 167994 117%nat 570%nat);(L 167979 113%nat 116%nat);(L 167973 107%nat 164%nat);(L 167967 2%nat 337%nat);(L 256315 863%nat 233%nat);(L 170323 383%nat 1003%nat);(L 170315 15%nat 98%nat);(L 168010 2%nat 227%nat);(L 256305 863%nat 223%nat);(L 167987 2%nat 334%nat);(L 256321 863%nat 239%nat);(L 167960 102%nat 775%nat);(L 167940 67%nat 436%nat);(L 167949 2%nat 336%nat);(L 256312 863%nat 230%nat)];
[(L 170823 385%nat 156%nat);(L 170816 132%nat 802%nat);(L 170804 130%nat 538%nat);(L 168244 129%nat 104%nat);(L 168225 123%nat 650%nat);(L 168215 120%nat 358%nat);(L 168204 2%nat 504%nat);(L 256349 863%nat 267%nat);(L 168203 117%nat 622%nat);(L 168194 114%nat 6%nat);(L 168188 107%nat 243%nat);(L 168183 2%nat 549%nat);(L 256344 863%nat 262%nat);(L 170820 383%nat 1004%nat);(L 170812 110%nat 454%nat);(L 168236 2%nat 436%nat);(L 256334 863%nat 252%nat);(L 168201 2%nat 546%nat);(L 256350 863%nat 268%nat);(L 168178 103%nat 13%nat);(L 168169 67%nat 456%nat);(L 168175 2%nat 548%nat);(L 256341 863%nat 259%nat)];
[(L 171430 385%nat 157%nat);(L 171426 132%nat 809%nat);(L 171420 130%nat 548%nat);(L 168352 129%nat 117%nat);(L 168350 123%nat 666%nat);(L 168346 120%nat 389%nat);(L 168340 2%nat 720%nat);(L 256378 863%nat 296%nat);(L 168334 117%nat 647%nat);(L 168329 114%nat 33%nat);(L 168328 107%nat 277%nat);(L 168327 2%nat 767%nat);(L 256373 863%nat 291%nat);(L 171428 383%nat 1005%nat);(L 171424 110%nat 455%nat);(L 168351 2%nat 651%nat);(L 256363 863%nat 281%nat);(L 168330 2%nat 764%nat);(L 256379 863%nat 297%nat);(L 168326 103%nat 46%nat);(L 168320 67%nat 476%nat);(L 168325 2%nat 766%nat);(L 256370 863%nat 288%nat)];
[(L 171944 385%nat 158%nat);(L 171937 132%nat 813%nat);(L 171926 130%nat 555%nat);(L 168462 129%nat 124%nat);(L 168459 123%nat 673%nat);(L 168458 120%nat 405%nat);(L 168457 2%nat 942%nat);(L 256407 863%nat 325%nat);(L 168456 117%nat 657%nat);(L 168444 114%nat 42%nat);(L 168439 107%nat 308%nat);(L 168436 2%nat 991%nat);(L 256402 863%nat 320%nat);(L 171941 383%nat 1006%nat);(L 171934 110%nat 456%nat);(L 168461 2%nat 872%nat);(L 256392 863%nat 310%nat);(L 168450 2%nat 988%nat);(L 256408 863%nat 326%nat);(L 168435 103%nat 76%nat);(L 168433 67%nat 496%nat);(L 168434 2%nat 990%nat);(L 256399 863%nat 317%nat)];
[(L 172506 385%nat 159%nat);(L 172500 132%nat 817%nat);(L 172486 130%nat 559%nat);(L 168710 129%nat 131%nat);(L 168706 123%nat 680%nat);(L 168704 120%nat 418%nat);(L 168702 2%nat 1170%nat);(L 256436 863%nat 354%nat);(L 168700 117%nat 667%nat);(L 168696 114%nat 51%nat);(L 168693 107%nat 336%nat);(L 168691 2%nat 1221%nat);(L 256431 863%nat 349%nat);(L 172505 383%nat 1007%nat);(L 172495 110%nat 457%nat);(L 168708 2%nat 1099%nat);(L 256421 863%nat 339%nat);(L 168698 2%nat 1218%nat);(L 256437 863%nat 355%nat);(L 168689 103%nat 103%nat);(L 168685 67%nat 516%nat);(L 168687 2%nat 1220%nat);(L 256428 863%nat 346%nat)];
[(L 173158 385%nat 160%nat);(L 173144 132%nat 821%nat);(L 173110 130%nat 563%nat);(L 168868 129%nat 135%nat);(L 168860 123%nat 687%nat);(L 168856 120%nat 428%nat);(L 168852 3%nat 4%nat);(L 256465 863%nat 383%nat);(L 168848 117%nat 677%nat);(L 168842 114%nat 60%nat);(L 168838 107%nat 361%nat);(L 168835 3%nat 57%nat);(L 256460 863%nat 378%nat);(L 173150 383%nat 1008%nat);(L 173133 110%nat 458%nat);(L 168864 2%nat 1332%nat);(L 256450 863%nat 368%nat);(L 168845 3%nat 54%nat);(L 256466 863%nat 384%nat);(L 168831 103%nat 127%nat);(L 168823 67%nat 536%nat);(L 168827 3%nat 56%nat);(L 256457 863%nat 375%nat)];
[(L 173814 385%nat 161%nat);(L 173799 132%nat 825%nat);(L 173780 130%nat 567%nat);(L 169026 129%nat 139%nat);(L 169019 123%nat 691%nat);(L 169015 120%nat 435%nat);(L 169011 3%nat 244%nat);(L 256494 863%nat 412%nat);(L 169007 117%nat 687%nat);(L 168999 114%nat 69%nat);(L 168995 107%nat 383%nat);(L 168991 3%nat 299%nat);(L 256489 863%nat 407%nat);(L 173806 383%nat 1009%nat);(L 173793 110%nat 459%nat);(L 169022 3%nat 171%nat);(L 256479 863%nat 397%nat);(L 169003 3%nat 296%nat);(L 256495 863%nat 413%nat);(L 168987 103%nat 148%nat);(L 168977 67%nat 556%nat);(L 168982 3%nat 298%nat);(L 256486 863%nat 404%nat)];
[(L 174896 385%nat 162%nat);(L 174885 132%nat 829%nat);(L 174862 130%nat 571%nat);(L 169189 129%nat 143%nat);(L 169181 123%nat 695%nat);(L 169178 120%nat 439%nat);(L 169174 3%nat 490%nat);(L 256523 863%nat 441%nat);(L 169170 117%nat 694%nat);(L 169164 114%nat 75%nat);(L 169158 107%nat 396%nat);(L 169154 3%nat 546%nat);(L 256518 863%nat 436%nat);(L 174893 383%nat 1010%nat);(L 174883 110%nat 460%nat);(L 169185 3%nat 416%nat);(L 256508 863%nat 426%nat);(L 169167 3%nat 543%nat);(L 256524 863%nat 442%nat);(L 169150 103%nat 166%nat);(L 169142 67%nat 575%nat);(L 169146 3%nat 545%nat);(L 256515 863%nat 433%nat)]].
Definition pin i (n:nat):=nth n (nth i lanes []) (L 0 0 0).
Definition valid i:=t (L 256533 863 451) 8 (Z.of_nat i).
Definition test f i:=let p:=pin i in
 GprPermitFast.shape_b f (p 7%nat) 6 &&
 GprPermitFast.shape_b f (p 12%nat) 32 &&
 GprPermitFast.shape_b f (p 13%nat) 1 &&
 GprPermitFast.shape_b f (p 14%nat) 1 &&
 GprPermitFast.shape_b f (p 15%nat) 1 &&
 GprPermitFast.shape_b f (p 16%nat) 1 &&
 GprPermitFast.shape_b f (p 17%nat) 1 &&
 GprPermitFast.shape_b f (p 18%nat) 1 &&
 GprPermitFast.shape_b f (p 20%nat) 1 && GprPermitFast.shape_b f (p 22%nat) 3 &&
 drives_b f (p 19%nat) 1 (VExprBinOp VBinLAnd (op (p 20%nat)) (op (p 21%nat))) && drives_b f (p 21%nat) 1 (VExprUniOp VUniNot (op (p 22%nat))) &&
 drives_b f (p 0%nat) 1 (VExprBinOp VBinBAnd (op (p 1%nat)) (op (p 13%nat))) &&
 drives_b f (p 1%nat) 1 (VExprBinOp VBinBAnd (op (p 2%nat)) (op (p 14%nat))) &&
 drives_b f (p 2%nat) 1 (VExprBinOp VBinBAnd (tap_expr 1 (valid i)) (op (p 3%nat))) &&
 drives_b f (p 3%nat) 1 (VExprBinOp VBinLAnd (op (p 4%nat)) (op (p 15%nat))) &&
 drives_b f (p 4%nat) 1 (VExprBinOp VBinLAnd (op (p 5%nat)) (op (p 16%nat))) &&
 drives_b f (p 5%nat) 1 (VExprBinOp VBinLAnd (op (p 8%nat)) (op (p 6%nat))) &&
 drives_b f (p 6%nat) 1 (VExprUniOp VUniOr (op (p 7%nat))) &&
 drives_b f (p 8%nat) 1 (VExprBinOp VBinLAnd (op (p 9%nat)) (op (p 17%nat))) &&
 drives_b f (p 9%nat) 1 (VExprBinOp VBinLAnd (op (p 10%nat)) (op (p 18%nat))) &&
 drives_b f (p 10%nat) 1 (VExprBinOp VBinLAnd (op (p 19%nat)) (op (p 11%nat))) &&
 drives_b f (p 11%nat) 1 (VExprUniOp VUniNot (op (p 12%nat))).
Definition wires i:=let p:=pin i in
 atwidth (p 7%nat) 6 /\
 atwidth (p 12%nat) 32 /\
 atwidth (p 13%nat) 1 /\
 atwidth (p 14%nat) 1 /\
 atwidth (p 15%nat) 1 /\
 atwidth (p 16%nat) 1 /\
 atwidth (p 17%nat) 1 /\
 atwidth (p 18%nat) 1 /\
 atwidth (p 20%nat) 1 /\ atwidth (p 22%nat) 3 /\
 drives (p 19%nat) 1 (VExprBinOp VBinLAnd (op (p 20%nat)) (op (p 21%nat))) /\ drives (p 21%nat) 1 (VExprUniOp VUniNot (op (p 22%nat))) /\
 drives (p 0%nat) 1 (VExprBinOp VBinBAnd (op (p 1%nat)) (op (p 13%nat))) /\
 drives (p 1%nat) 1 (VExprBinOp VBinBAnd (op (p 2%nat)) (op (p 14%nat))) /\
 drives (p 2%nat) 1 (VExprBinOp VBinBAnd (tap_expr 1 (valid i)) (op (p 3%nat))) /\
 drives (p 3%nat) 1 (VExprBinOp VBinLAnd (op (p 4%nat)) (op (p 15%nat))) /\
 drives (p 4%nat) 1 (VExprBinOp VBinLAnd (op (p 5%nat)) (op (p 16%nat))) /\
 drives (p 5%nat) 1 (VExprBinOp VBinLAnd (op (p 8%nat)) (op (p 6%nat))) /\
 drives (p 6%nat) 1 (VExprUniOp VUniOr (op (p 7%nat))) /\
 drives (p 8%nat) 1 (VExprBinOp VBinLAnd (op (p 9%nat)) (op (p 17%nat))) /\
 drives (p 9%nat) 1 (VExprBinOp VBinLAnd (op (p 10%nat)) (op (p 18%nat))) /\
 drives (p 10%nat) 1 (VExprBinOp VBinLAnd (op (p 19%nat)) (op (p 11%nat))) /\
 drives (p 11%nat) 1 (VExprUniOp VUniNot (op (p 12%nat))).
Local Lemma local_ok (f:WbRobMask.lookup_fn) (E0:forall p n,f p n=row_at cells p n) i:test f i=true -> wires i.
Proof.
 unfold test,wires. cbv zeta. rewrite !andb_true_iff.
 intros A. repeat match goal with X:_ /\ _ |- _=>destruct X end.
 repeat split;match goal with
 | A:GprPermitFast.shape_b _ ?l ?w=true |- atwidth ?l ?w =>
  apply GprPermitFast.shape_ok in A; unfold WbRobMask.shape in A; rewrite E0 in A;exact A
 | A:drives_b _ ?l _ _=true |- drives ?l _ _ =>
  apply drives_ok in A;unfold WbRobMask.eqn_at in A;rewrite E0 in A;exact A end.
Qed.
Lemma sound ps i:test (WbRobMask.cache ps) i=true -> wires i.
Proof. apply local_ok. exact (WbRobMask.cache_ok ps). Qed.
Local Definition mask := Eval vm_compute in
  let ps := [102;103;3;385;132;130;129;123;120;2;863;117;113;107;383;15;102;114;110;103;3]%nat in
  map (fun n=>existsb (Nat.eqb n) ps) (seq 0 (S (fold_right Nat.max O ps))).
Lemma checked i:(i<8)%nat -> wires i.
Proof.
 intro I.
 assert (C:(let f:=ResultCheck.cache mask in forallb (test f) (seq 0 8))=true) by (vm_compute;reflexivity).
 apply (local_ok _ (ResultCheck.cache_ok mask)). cbv zeta in C. apply forallb_forall with (x:=i) in C;[exact C|apply in_seq;lia].
Qed.
Lemma layout i:(i<8)%nat -> proper 1 (valid i) /\
 id (pin i 0)=id (StateNextFresh.move (StateNextFresh.port i)) /\
 id (pin i 7)=MoveFlow.dec i /\ id (pin i 12)=NpcDeepFlow.dec NpcDeepFlow.Imm i /\ id (pin i 22)=NpcDeepFlow.dec NpcDeepFlow.Fn3 i.
Proof.
 intro I. split.
 - unfold proper,valid. split;[vm_compute;auto|cbn [t offset size];lia].
 - do 8 (destruct i;[repeat split;reflexivity|]);lia.
Qed.
End MoveGate.
