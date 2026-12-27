From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWbRobMask.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutGprPositiveMask.

From Huma Require Import HumaDutNpcDeepIqLayout.

From Huma Require Import HumaDutStqFastTypeQBDReady.
From Huma Require Import HumaDutStqFastTypeQBDSelect HumaDutStqFastTypeQBDOneHot HumaDutStqFastTypeQBStdIssue HumaDutStqFastTypeQBStdTree.
From Huma Require Import HumaDutStqFastTypeQBDRead HumaDutStqFastTypeQBDMask HumaDutStqFastTypeQBDFf HumaDutStqFastTypeQBDRow HumaDutStqFastTypeQBStdCond HumaDutStqFastTypeQBStdWire HumaDutStqFastTypeQBStdEdge HumaDutGprPermitPins HumaDutLoadCore HumaDutReadRoute HumaDutCsrIrq HumaDutArbKill.
Import LoadLogic ReadZero MatchTree MatchExtract MatchFtqBus StqFastTypeQBDReady.
From Huma Require Import HumaDutBus HumaDutGuard HumaDutTrace HumaDutEdge HumaDutMatchDecodeBus HumaDutTrapLogic HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutWbBase HumaDutStqFastTypeQBWakePins HumaDutStqFastTypeQBWakeSelect.
Import Bus StqFastTypeQBWakePins.
From Huma Require Import HumaDutStore HumaDutPack HumaDutStqFastTypeQBWakeEdge HumaDutCapture.
Import StqFastTypeQBWakeEdge NativeStore.
From Huma Require Import HumaDutStqFastTypeQBWakeBus HumaDutStqFastTypeQBDHistory HumaDutStqFastTypeQBDTag HumaDutStqFastTypeQBDUnique HumaDutStqFastTypeQBStdSlots HumaDutStqFastTypeQBStdBus HumaDutStqFastTypeQBStdNormal HumaDutStqDataIssue HumaDutWbRobRetained HumaDutMatchDiagTrace HumaDutStqWrite.
From Huma Require Import HumaDutStqFastTypeQBWakeHistory HumaDutStqFastTypeQBDExclusive HumaDutStqFastTypeQBStdWrite HumaDutSelect.
From Huma Require Import HumaDutStqFastTypeQBWakeMask.
Module StqFastTypeQBWakePort.
Import StqFastTypeQBWakeBus StqFastTypeQBWakeMask.
Lemma read d st e l n : observed d st -> drives l 1 (access e) ->
 Select.good d st 7 e n -> flag st (id l)=awakened st n.
Proof.
 intros H W [A X].
 destruct (PhysicalPc.get _ _ H 14319 128 524 436 ltac:(vm_compute;auto)) as [B Y].
 set (u:=word st 14319).
 assert (R:rd d st (id l) = value 1 ((Z.shiftr u n) mod 2^1)).
 { apply (compute _ _ H _ _ _ _ _ _ W).
   unfold ev,RV.resize,RV.cast,access,op,node. cbn [evalExpr sfbits].
   unfold rd in Y. unfold ev in X. rewrite X,Y. fold u.
   change (Sret (HMapBits (szBAnd
     (szCastV (Build_SZ 1 32 false)
        (Build_SZ (Z.shiftr (u mod 2^128) (((n mod 2^7) * 1) mod 2^32)) 128 false))
     (Build_SZ (2^1-1) 1 false))) = value 1 ((Z.shiftr u n) mod 2^1)).
   change (0<=n<2^7) in A. rewrite (Z.mod_small u (2^128) B),(Z.mod_small n (2^7) A),Z.mul_1_r,
      (Z.mod_small n (2^32) ltac:(lia)).
   change (Sret (HMapBits (szBAnd (Build_SZ ((Z.shiftr u n) mod 2^1) 1 false)
     (Build_SZ (2^1-1) 1 false))) = value 1 ((Z.shiftr u n) mod 2^1)).
   rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity. }
 unfold flag. unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ R).
 unfold awakened. fold u. change (((Z.shiftr u n) mod 2^1 =? 1)=Z.testbit u n).
 assert (E:0<=n) by exact (proj1 A).
 change ((((Z.shiftr u n) mod 2)=?1)=Z.testbit u n).
 rewrite <-Z.bit0_mod,Z.shiftr_spec,Z.add_0_l by lia. destruct (Z.testbit u n);reflexivity.
Qed.
Definition src l:=nth l [L 224501 650 973;L 224537 650 974;L 224571 650 975;L 224607 650 976] z.
Definition test l:=nth l [L 31462 725 3;L 31476 726 6;L 31489 727 9;L 31501 728 12] z.
Definition mark l:=nth l [L 31463 725 4;L 31477 726 7;L 31490 727 10;L 31502 728 13] z.
Definition inv l:=nth l [L 31466 743 1056;L 31478 743 1059;L 31491 743 1078;L 31503 743 1081] z.
Definition slice l i n:=tap_expr n (ReadZero.t (src l) 168 i).
Lemma pins l : (l<4)%nat ->
 atwidth (src l) 168 /\
 drives (test l) 1 (la (slice l 127 1) (slice l 124 1)) /\
 drives (mark l) 1 (access (slice l 147 7)) /\
 drives (inv l) 1 (VExprUniOp VUniNot (op (mark l))) /\
 drives (request l) 1 (la (op (test l)) (op (inv l))).
Proof. do 4 (destruct l;[intro;vm_compute;repeat split|]);lia. Qed.
Lemma ask d st l : observed d st -> (l<4)%nat -> flag st (id (request l))=false ->
 let z:=word st (id (src l)) in
 Z.testbit z 127=true -> Z.testbit z 124=false \/ awakened st (StqWrite.cut z 147 7)=true.
Proof.
 intros H L0 N z. destruct (pins _ L0) as (A&B&C&D&E).
 assert (G:forall i n,0<=i -> 0<n -> i+n<=168 ->
   Select.good d st n (slice l i n) (StqWrite.cut z i n)).
 { intros i n I W Q. apply (good_tap _ _ H n (ReadZero.t (src l) 168 i) W).
   split;[exact A|]. change (0<=i /\ i+n<=168 /\ 168<2^32);lia. }
 assert (R:forall i,0<=i<168 -> ev d st (slice l i 1)=value 1 (Z.b2z (Z.testbit z i))).
 { intros i I. destruct (G i 1 ltac:(lia) ltac:(lia) ltac:(lia)) as [X Y].
   rewrite Y,<-Reclaim.extract by lia. unfold StqWrite.cut in X |- *.
   destruct (ReadZero.bool1 _ X) as [b V]. rewrite V. destruct b;reflexivity. }
 pose proof (ReadZero.logical _ _ H _ _ _ _ _ B (R 127 ltac:(lia)) (R 124 ltac:(lia))) as Z0.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ D (tap_bit _ _ H _ _ _ (width_of _ _ _ C))) as V.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ E Z0 V) as U.
 rewrite (ReadRoute.bit_value _ _ _ _ U),(read _ _ _ _ _ H C (G 147 7 ltac:(lia) ltac:(lia) ltac:(lia))) in N.
 intro T. rewrite T,andb_true_l,andb_false_iff,negb_false_iff in N. exact N.
Qed.
End StqFastTypeQBWakePort.
