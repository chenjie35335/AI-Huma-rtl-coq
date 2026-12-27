From Coq Require Import btauto.Btauto.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutPtwNextHit HumaDutMatchFtqLogic HumaDutCapture HumaDutPrfEdge HumaDutCsrIrq.
From Huma Require Import HumaDutPipelineLoadHeldMmLlcMath HumaDutPipelineLoadHeldMmLlcPins.
Import PipelineLoadHeldMmLlcMath PipelineLoadHeldMmLlcPins.
From Huma Require Import HumaDutPipelineLoadHeldMmLlcStage.
Import PipelineLoadHeldMmLlcStage.
Module PipelineLoadHeldMmLlcQueue.
Section Logic.
Variables d st after:State.
Hypotheses (H:observed d st) (U:DutEdge.updates d st after).
Local Notation B:=(PhysicalGuard.read d st).
Local Notation G:=(good d st 4).
Lemma updated r d0: observed d0 st -> B 2 r -> DutEdge.updates d0 st after -> count after=if r then sum st else 0.
Proof.
 intros H0 R U0. pose proof (LoadLogic.mux d st H 279216 267 452 4 2 (node 196174) (RV.lit 4 0) _ _ 0
  ltac:(vm_compute;reflexivity) ltac:(lia) R (total _ _ H) ltac:(split;[lia|reflexivity])) as X.
 unfold count,word. rewrite (EdgeRetire.capture _ _ _ 268598 4 279216 871 1335 267 452 H0 U0
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)).
 exact (MatchFtqBus.same _ _ _ _ _ X).
Qed.
Lemma pop_valid:pop st=true -> count st<>0.
Proof.
 pose proof (CsrIrq.land _ _ H 196164 102 657 196163 194940 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 196163 67 308 ltac:(vm_compute;auto)) (tap_bit _ _ H 194940 67 273 ltac:(vm_compute;auto))) as X.
 pose proof (CsrIrq.land _ _ H 196163 67 308 196247 196162 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 196247 16 448 ltac:(vm_compute;auto)) (tap_bit _ _ H 196162 16 389 ltac:(vm_compute;auto))) as Y.
 unfold pop. rewrite (ReadRoute.bit_value _ _ _ _ X),(ReadRoute.bit_value _ _ _ _ Y),!andb_true_iff.
 intros [[T _] _] K.
 pose proof (proj2 (PhysicalPc.get _ _ H 268598 4 871 1335 ltac:(vm_compute;auto))) as A.
 unfold count in K. rewrite K in A.
 assert (D:B 196247 false).
 { apply (compute d st H 196247 1 16 448 (VExprUniOp VUniOr (node 268598)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,RV.resize,RV.cast,node. cbn [evalExpr sfbits]. unfold rd in A. rewrite A. reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ D) in T. discriminate.
Qed.
Lemma enabled: sources st ->
 (a st=true -> word st 268685=0) /\
 (b st=true -> word st 197696=0) /\
 (c st=true -> word st 197711=0).
Proof.
 intros [A [B0 C]].
 split. { pose proof (CsrIrq.land _ _ H 196167 128 303 195890 196166 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 195890 123 486 ltac:(vm_compute;auto)) (tap_bit _ _ H 196166 111 567 ltac:(vm_compute;auto))) as X.
   unfold a. rewrite (ReadRoute.bit_value _ _ _ _ X),andb_true_iff. intros [T _]. exact (A T). }
 split. { pose proof (CsrIrq.land _ _ H 196170 222 57 195888 196169 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 195888 218 53 ltac:(vm_compute;auto)) (tap_bit _ _ H 196169 132 675 ltac:(vm_compute;auto))) as X.
   unfold b. rewrite (ReadRoute.bit_value _ _ _ _ X),andb_true_iff. intros [T _]. exact (B0 T). }
 { pose proof (CsrIrq.land _ _ H 196173 250 1001 195886 196172 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 195886 168 195 ltac:(vm_compute;auto)) (tap_bit _ _ H 196172 250 24 ltac:(vm_compute;auto))) as X.
   unfold c. rewrite (ReadRoute.bit_value _ _ _ _ X),andb_true_iff. intros [T _]. exact (C T). }
Qed.
Definition shiftval i:=if Nat.ltb i 8 then entries st (S i) else 0.
Lemma old i:(i<9)%nat -> G (node (268608+Z.of_nat i)) (entries st i).
Proof.
 intro I. apply (PhysicalPc.get _ _ H _ 4 871 (1345+i)).
 do 9 (destruct i;[vm_compute;auto|]);lia.
Qed.
Lemma shift i:(i<9)%nat -> G (next i) (shiftval i).
Proof.
 intro I. unfold next,shiftval. destruct (Nat.ltb_spec i 8);[|split;[lia|reflexivity]].
 replace (268609+Z.of_nat i) with (268608+Z.of_nat (S i)) by lia. apply old. lia.
Qed.
Lemma shifted i:safe st -> (i<9)%nat -> Z.of_nat i<x st ->
 (if pop st then shiftval i else entries st i)=0.
Proof.
 intros A I X. unfold x,minus in X.
 pose proof (proj1 (PhysicalPc.get _ _ H 268598 4 871 1335 ltac:(vm_compute;auto))) as C. change (0<=count st<16) in C.
 destruct (pop st) eqn:T.
 - pose proof (pop_valid T). change (Z.of_nat i<(count st-1) mod 16) in X.
   rewrite Z.mod_small in X by lia. unfold shiftval. destruct (Nat.ltb_spec i 8);[apply A;lia|reflexivity].
 - change (Z.of_nat i<(count st-0) mod 16) in X. rewrite Z.mod_small in X by lia. apply A;lia.
Qed.
Lemma row i: safe st -> sources st -> (i<9)%nat -> Z.of_nat i<sum st -> entries after i=0.
Proof.
 intros A S I K. destruct (enabled S) as [A0 [A1 A2]].
 destruct (checked i I) as (Y&W&D&P&Q&F).
 assert (N:0<=Z.of_nat i<9) by lia.
 destruct (insert _ _ H _ _ _ _ _ _ _ _ _ _ _ _ N P (xp _ _ H)
   (tap_bit _ _ H 196167 128 303 ltac:(vm_compute;auto))
   (PhysicalPc.get _ _ H 268685 4 872 7 ltac:(vm_compute;auto)) A0
   (tap_bit _ _ H 196164 102 657 ltac:(vm_compute;auto))
   (shift i I) (shifted i A I)) as (e&v&R&T&X).
 destruct (insert _ _ H _ _ _ _ _ _ _ _ _ _ _ _ N Q (yp _ _ H)
   (tap_bit _ _ H 196170 222 57 ltac:(vm_compute;auto))
   (PhysicalPc.get _ _ H 197696 4 197 211 ltac:(vm_compute;auto)) A1 R T X) as (e1&v1&R1&T1&X1).
 destruct (insert _ _ H _ _ _ _ _ _ _ _ _ _ _ _ N F (zp _ _ H)
   (tap_bit _ _ H 196173 250 1001 ltac:(vm_compute;auto))
   (PhysicalPc.get _ _ H 197711 4 134 26 ltac:(vm_compute;auto)) A2 R1 T1 X1) as (e2&v2&R2&T2&X2).
 pose proof (old _ I) as O. rewrite <-Y in O.
 pose proof (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ 4 _ _ _ _ _ _ D ltac:(lia) R2 T2 O)) as M.
 unfold entries,word. rewrite <-Y,(EdgeRetire.capture _ _ _ _ _ _ _ _ _ _ H U W (width_of _ _ _ D) ltac:(lia)).
 exact (eq_trans M (X2 K)).
Qed.
End Logic.
Theorem transition init env s j:DutTrace.legal init env s (S j) ->
 ((0<j)%nat -> safe (fst(s j)) /\ sources (fst(s j))) -> safe (fst(s(S j))).
Proof.
 intros L J i I K.
 destruct (DutEdge.at_edge _ _ _ _ L) as (d&H&U).
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (e&G&R&D).
 pose proof (R _ _ _ Retire.reset_row) as E.
 change (rd e (fst(s j)) 2=sfind 2 (env j)) in E.
 destruct (D _ _ _ Retire.reset_row) as (v&W&X).
 change (sfind 2 (env j)=value 1 v) in X. change (0<=v<2) in W. rewrite X in E.
 assert (v=0 \/ v=1) as [->| ->] by lia.
 - rewrite (updated e _ _ G false d H E U) in K. lia.
 - rewrite (updated e _ _ G true d H E U) in K.
   assert (P:(0<j)%nat).
   { destruct j;[|lia]. destruct L as (m&ins&outs&r&T&Z&Y&B&_&[_ R0]&_).
     change (sfind 2 (env O)=value 1 0) in R0. rewrite R0 in X. discriminate. }
   exact (row d _ _ H U i (proj1 (J P)) (proj2 (J P)) I K).
Qed.
Theorem id_zero init env s k:DutTrace.legal init env s k -> (0<k)%nat ->
 (forall j, (0<j<k)%nat -> sources (fst(s j))) ->
 word (fst(s k)) 268598<>0 -> word (fst(s k)) 268608=0.
Proof.
 intros L P A T.
 assert (Q:safe (fst(s k))).
 { clear T. induction k as [|k IH];[lia|]. apply (transition _ _ _ _ L).
   intro J. split;[apply (IH (DutEdge.previous _ _ _ _ L) J);intros;apply A;lia|apply A;lia]. }
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (PhysicalPc.get _ _ H 268598 4 871 1335 ltac:(vm_compute;auto))) as W.
 exact (Q O ltac:(lia) ltac:(unfold count;lia)).
Qed.
End PipelineLoadHeldMmLlcQueue.

