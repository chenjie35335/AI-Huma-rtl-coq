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
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPermit HumaDutMemReadyPermit
 HumaDutStqFastTypeOpen HumaDutStqFastTypeScPath HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins
 HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace HumaDutReadRoute.
From Huma Require Import HumaDutStqArray HumaDutGprPermitPins.
From Huma Require Import HumaDutExLoadMaskCore HumaDutStqFastTypeScFirst HumaDutStqFastTypeScShift HumaDutStqFastTypeScGrant HumaDutSqCursor HumaDutStqArray.
Module StqFastTypeQCutRotate.
Import WbRobMask GprPermitFast.
Definition whole (l:link) := Tap (id l) 1 None (ReadZero.page l) (idx l).
Definition bank := (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117449 502 648)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117447 502 649))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117445 502 650)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117442 502 651)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117440 502 652)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117438 502 653))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117435 502 654)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117433 502 655))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117431 502 656)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117429 502 657))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117426 502 658)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117424 502 659)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117422 502 660)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117419 502 661))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117417 502 662)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117415 502 663)))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117412 502 664)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117410 502 665))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117408 502 666)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117406 502 667)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117403 502 668)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117401 502 669))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117399 502 670)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117396 502 671))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117394 502 672)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117392 502 673))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117389 502 674)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117387 502 675)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117385 502 676)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117383 502 677))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117380 502 678)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117378 502 679))))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117376 502 680)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117373 502 681))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117371 502 682)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117369 502 683)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117366 502 684)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117364 502 685))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117362 502 686)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117360 502 687))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117357 502 688)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117355 502 689))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117353 502 690)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117350 502 691)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117348 502 692)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117346 502 693))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117344 502 694)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117342 502 695)))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117340 502 696)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117338 502 697))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117336 502 698)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117334 502 699)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117332 502 700)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117329 502 701))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117327 502 702)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117325 502 703))))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117323 502 704)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117321 502 705))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117319 502 706)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117317 502 707)))))
 (ArbBus.Cat (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117314 502 708)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117312 502 709))))
 (ArbBus.Cat (ArbBus.Wire 1 (whole (ReadZero.L 117310 502 710)))
 (ArbBus.Wire 1 (whole (ReadZero.L 117308 502 711))))))))).
Lemma width : ArbBus.width bank=64.
Proof. reflexivity. Qed.
Lemma valid : ArbBus.valid bank.
Proof. vm_compute;repeat constructor. Qed.
Import StqFastTypeScShift.
Definition pair := join 128 64 (ArbBus.expr bank) (ArbBus.expr bank).
Definition head st := word st 247224.
Lemma twice z x : 0<=x<128 -> Z.testbit (parts z z 64 64) x = Z.testbit z (x mod 64).
Proof.
 intro X. unfold parts. rewrite Z.lor_spec. destruct (Z_lt_ge_dec x 64).
 - rewrite Z.shiftl_spec_low,Z.mod_pow2_bits_low,(Z.mod_small x 64) by lia;reflexivity.
 - rewrite Z.shiftl_spec,Z.mod_pow2_bits_low,Z.mod_pow2_bits_high,orb_false_r by lia.
   assert (x mod 64 = x-64) by (symmetry;apply Z.mod_unique with 1;lia).
   congruence.
Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.

Lemma rotate i : 0<=i<64 ->
 Z.testbit (word st 117450) i=Z.testbit (ArbBus.val st bank) ((i+head st) mod 64).
Proof.
 intro I. pose proof (ArbBus.evaluate d st _ H valid) as V. rewrite width in V.
 pose proof (LoadAddress.combine d st 64 64 _ _ _ _ ltac:(lia) ltac:(lia) V V) as E.
 set (v:=ArbBus.val st bank) in *. set (p:=parts v v 64 64) in *.
 change (good d st 128 pair p) in E.
 destruct (PhysicalPc.get d st H 247224 6 856 714 ltac:(vm_compute;auto)) as [B T].
 fold (head st) in B,T. destruct E as [P W].
 assert (A:rd d st 117450=value 128 (Z.shiftr p (head st) mod 2^128)).
 { apply (compute d st H 117450 128 503 608 (VExprBinOp VBinShr pair (node 247224))
     _ ltac:(vm_compute;reflexivity)).
   apply ExLoadMask.truncate;[lia|]. unfold ev. cbn [evalExpr]. unfold ev in W. rewrite W.
   unfold node. cbn [evalExpr]. unfold rd in T. rewrite T.
   change (value 128 (Z.shiftr (p mod 2^128) (head st mod 2^6))=value 128 (Z.shiftr p (head st))).
   now rewrite (Z.mod_small _ _ P),(Z.mod_small _ _ B). }
 rewrite (proj1 (typed d st H 503 608 117450 128 ltac:(vm_compute;auto))) in A.
 unfold word at 1. rewrite A.
 change (Z.testbit (Z.shiftr p (head st) mod 2^128) i=Z.testbit v ((i+head st) mod 64)).
 rewrite Z.mod_pow2_bits_low,Z.shiftr_spec by lia. apply twice. lia.
Qed.
End Logic.
End StqFastTypeQCutRotate.
