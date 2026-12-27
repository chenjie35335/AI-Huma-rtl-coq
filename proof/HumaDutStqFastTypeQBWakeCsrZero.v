From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutBus HumaDutGuard HumaDutTrace HumaDutEdge HumaDutWbBase.
Import Bus.
From Huma Require Import HumaDutCapture.

From Huma Require Import HumaDutNpcDeepLdIqBusyBits HumaDutStqFastTypeQBWakeDemand.
From Huma Require Import HumaDutStqFastTypeQBWakeCsrNonzero HumaDutStqFastTypeQPlain HumaDutNpcDeepLdIqBusySet
 HumaDutStore HumaDutFrame HumaNative HumaDutCsrIrq HumaDutReadRoute HumaDutMatchDecodeBus HumaDutGprPermit.
Module StqFastTypeQBWakeCsrZero.
Import Frame NpcDeepLdIqBusySet NpcDeepLdIqBusyBits.
Definition zero_pin i:=nth i [L 225592 0 798;L 225594 0 926;L 225597 0 1054;L 225600 0 1182;
 L 225603 0 1310;L 225606 0 1438;L 225609 1 59;L 225612 1 187] (L 0 0 0).
Definition ask i:=nth i [L 225593 447 506;L 225595 458 491;L 225598 464 18;L 225601 464 146;
 L 225604 464 274;L 225607 464 402;L 225610 464 530;L 225613 464 750] (L 0 0 0).
Lemma pins i : (i<8)%nat ->
 drives (zero_pin i) 1 (VExprUniOp VUniNot (op (nm i))) /\
 drives (ask i) 1 (VExprBinOp VBinLAnd (op (en i)) (op (zero_pin i))).
Proof. intro I. do 8 (destruct i;[vm_compute;split;reflexivity|]);lia. Qed.
Lemma absent init env s t : DutTrace.legal init env s (S(S t)) ->
 StqFastTypeQPlain.no_atomic s (S(S t)) -> offered (fst(s(S t))) 0=false.
Proof.
 intros L N.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 set (st:=fst(s(S t))) in *.
 assert (Z:forall i,(i<8)%nat -> PhysicalGuard.read d st (id (ask i)) false).
 { intros i I. destruct (pins _ I) as [X Y]. destruct (shaped _ I) as [A [B E]].
   destruct (PhysicalPc.get _ _ H _ _ _ _ B) as [D W].
   assert (F:PhysicalGuard.read d st (id (zero_pin i)) (word st (id (nm i))=?0)).
   { apply (compute _ _ H _ _ _ _ _ _ X). unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
     unfold rd in W. rewrite W.
     set (x:=word st (id (nm i))) in *.
     assert (T:szUNot (Build_SZ x 7 false)=Build_SZ (Z.b2z (x=?0)) 1 false).
     { change (Build_SZ (Z.b2z (x mod 2^7=?0)) 1 false=Build_SZ (Z.b2z (x=?0)) 1 false).
       now rewrite (Z.mod_small _ _ D). }
     change (Sret (HMapBits (szBAnd (szCastV (Build_SZ 1 32 false) (szUNot (Build_SZ x 7 false))) (Build_SZ 1 1 false)))=NativeStore.value 1 (Z.b2z (x=?0))).
     rewrite T. destruct (x=?0);reflexivity. }
   pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ Y (tap_bit _ _ H _ _ _ A) F) as V.
   destruct (flag st (id (en i))) eqn:P;[|exact V].
   unfold st in V. rewrite E,(proj2 (Z.eqb_neq _ _) (StqFastTypeQBWakeCsrNonzero.tag _ _ _ _ _ L N I P)) in V. exact V. }
 pose proof (CsrIrq.lor _ _ H 225596 463 295 225593 225595 false false ltac:(vm_compute;reflexivity) (Z O ltac:(lia)) (Z 1%nat ltac:(lia))) as Y1.
 pose proof (CsrIrq.lor _ _ H 225599 465 340 225596 225598 false false ltac:(vm_compute;reflexivity) Y1 (Z 2%nat ltac:(lia))) as Y2.
 pose proof (CsrIrq.lor _ _ H 225602 468 128 225599 225601 false false ltac:(vm_compute;reflexivity) Y2 (Z 3%nat ltac:(lia))) as Y3.
 pose proof (CsrIrq.lor _ _ H 225605 471 182 225602 225604 false false ltac:(vm_compute;reflexivity) Y3 (Z 4%nat ltac:(lia))) as Y4.
 pose proof (CsrIrq.lor _ _ H 225608 473 439 225605 225607 false false ltac:(vm_compute;reflexivity) Y4 (Z 5%nat ltac:(lia))) as Y5.
 pose proof (CsrIrq.lor _ _ H 225611 475 407 225608 225610 false false ltac:(vm_compute;reflexivity) Y5 (Z 6%nat ltac:(lia))) as Y6.
 pose proof (CsrIrq.lor _ _ H 225614 478 529 225611 225613 false false ltac:(vm_compute;reflexivity) Y6 (Z 7%nat ltac:(lia))) as Y7.
 exact (ReadRoute.bit_value _ _ _ _ Y7).
Qed.
Theorem clear init env s j : DutTrace.legal init env s (S j) ->
 StqFastTypeQPlain.no_atomic s (S j) -> asleep (fst(s(S j))) 0=false.
Proof.
 induction j as [j IH] using lt_wf_ind. intros L N. set (st:=fst(s j)).
 destruct (DutEdge.at_edge _ _ _ _ L) as [m [M U]].
 pose proof (Capture.capture _ _ _ M U 128 (Tap 235498 128 None 848 857) (Tap 273753 128 None 570 623)
   ltac:(vm_compute;repeat split;try congruence)) as E.
 change (word (fst(s(S j))) 235498=word st 273753) in E.

 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (MatchDecodeBus.reset _ _ _ _ P) as (d&H&Run).
 assert (B:drives (ReadZero.L 273753 570 623) 128 (VExprCond (node 2) (node 7091) (RV.lit 128 0))) by (vm_compute;reflexivity).
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ 0 B ltac:(lia) Run
   (PhysicalPc.get _ _ H 7091 128 568 506 ltac:(vm_compute;auto)) ltac:(split;[lia|reflexivity])) as A.
 assert (Y:word st 273753=if MatchDecodeBus.powered (env j) then word st 7091 else 0).
 { unfold word at 1. pose proof (WbBase.observed_pin _ _ _ _ _ (proj2 A)) as T.
   change (sfind 273753 st=WbBase.bits 128 (if MatchDecodeBus.powered (env j) then word st 7091 else 0)) in T.
   rewrite T. reflexivity. }
 unfold asleep, StqFastTypeQBWakeDemand.asleep at 1. rewrite E,Y.
 destruct (MatchDecodeBus.powered (env j)) eqn:R;[|reflexivity].
 assert (J:(0<j)%nat). { clear - L R. destruct j;[rewrite (GprPermit.reset0 _ _ _ _ L) in R;discriminate R|lia]. }
 clear E Y M U A Run m B R. destruct j as [|j];[lia|].
 unfold st. rewrite (trace_all _ _ 0 H ltac:(lia)),(absent _ _ _ _ L N),
    (IH j ltac:(lia) P ltac:(intros a m U0;apply N;lia)). reflexivity.
Qed.
End StqFastTypeQBWakeCsrZero.
