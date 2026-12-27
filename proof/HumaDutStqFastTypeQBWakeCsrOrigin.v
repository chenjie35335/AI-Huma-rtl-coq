From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic.
From Huma Require Import HumaDutPrfEdge.
Import PrfEdge.

From Huma Require Import HumaDutCsrIrq HumaDutStqFastTypeQBHeldFirst.

From Huma Require Import HumaDutCsrNormalSlotGate HumaDutCsrNormalSlotMux
 HumaDutCsrNormalSlotHistory HumaDutCsrNormalBuffer HumaDutMatchDecodeBus HumaDutStqFastGate
 HumaDutStqDataMerge.

From Huma Require Import HumaDutStqFastTypeQBWakeCsrConflict HumaDutStqFastTypeQBHeldMul0.
Module StqFastTypeQBWakeCsrOrigin.
Import Select CsrNormalSlotMux CsrNormalSlotGate CsrNormalSlotHistory StqFastTypeQBWakeCsrConflict.
Lemma older d st a ex b :
  observed d st -> observed a st -> DutEdge.updates a st ex -> PhysicalGuard.read d st 2 b ->
  occupied ex=true -> load st=true \/ (flag st 52768=true /\ flag st 52778=true).
Proof.
  intros H J U R Q.
  pose proof (tap_bit _ _ H 52777 509 441 ltac:(vm_compute;auto)) as L.
  pose proof (tap_bit _ _ H 52768 296 94 ltac:(vm_compute;auto)) as Y.
  pose proof (CsrIrq.land _ _ H 52779 356 151 52768 52778 _ _ ltac:(vm_compute;reflexivity)
    Y (tap_bit _ _ H 52778 355 260 ltac:(vm_compute;auto))) as P.
  pose proof (CsrIrq.lor _ _ H 52780 511 481 52779 52777 _ _ ltac:(vm_compute;reflexivity) P L) as V.
  assert (T:good d st 1 (node 52780)
    (Z.b2z (flag st 52768 && flag st 52778 || load st))).
  { split;[destruct (flag st 52768 && flag st 52778 || load st);cbn;lia|exact V]. }
  assert (Z0:good d st 1 (RV.lit 1 0) 0) by (split;[lia|reflexivity]).
  pose proof (mux _ _ H 329599 513 552 1 2 (node 52780) (RV.lit 1 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) R T Z0) as X.
  pose proof (CsrNormalBuffer.sample d st H a ex 236702 1 329599 849 730 513 552 _ J U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia) X) as W.
  unfold occupied,flag in Q. rewrite W in Q.

  destruct b;[|discriminate Q]. destruct (load st);[auto|right].
  destruct (flag st 52768),(flag st 52778);try discriminate Q;auto.
Qed.
Theorem conflict init env s j :
 DutTrace.legal init env s j -> (0<j)%nat -> flag (fst(s j)) 52768=true ->
 available (fst(s(last_load s j))) ->
 flag (fst(s j)) 52753=false /\ flag (fst(s j)) 56672=false.
Proof.
 induction j as [|j IH];[lia|]. intros L B C A.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ L) as [f D].
 pose proof (CsrNormalSlotGate.live _ _ D C) as V.
 destruct (MatchDecodeBus.reset _ _ _ _ P) as [d [H X]].
 destruct (DutEdge.at_edge _ _ _ _ L) as [a [J U]].
 pose proof (proj1 (CsrNormalSlotGate.next _ _ H _ _ _ J U X V)) as Z.
 destruct (StqFastTypeQBHeldFirst.cases _ _ _ _ P) as [[_ Y]|[K R]].
 { unfold MatchDecodeBus.powered,flag,word in Z. change (sfind 2 (env j)=value 1 0) in Y. rewrite Y in Z. discriminate. }
 cbn [last_load] in A.
 destruct (load (fst(s j))) eqn:T.
 - pose proof (PrfEdge.running _ _ _ _ L R) as Q.
   split;[exact (alu_free _ _ _ Q D T A)|].
   exact (later _ _ _ Q D (proj1 (StqFastTypeQBHeldMul0.maintained _ _ _ _ P K))
     (proj1 (StqFastTypeQBHeldMul0.maintained _ _ _ _ L B)) A).
 - destruct (older _ _ _ _ _ H J U X V) as [Y|[S0 M]];[congruence|].
   destruct (IH P K S0 A) as [Y W]. rewrite (won _ _ H S0 Y W) in M. discriminate.
Qed.
Theorem clear init env s j v :
 DutTrace.legal init env s j -> (0<j)%nat ->
 available (fst(s(last_load s j))) ->
 StqDataMerge.hit (fst(s j)) v (StqFastGate.feed 24)=true ->
 (flag (fst(s j)) 52753 || flag (fst(s j)) 56672)=false.
Proof.
 intros L B X G. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 exact (proj2 (orb_false_iff _ _) (conflict _ _ _ _ L B (StqFastGate.grant24 _ _ _ H G) X)).
Qed.
End StqFastTypeQBWakeCsrOrigin.
