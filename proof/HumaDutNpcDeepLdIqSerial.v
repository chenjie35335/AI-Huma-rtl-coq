From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect.
Import Frame NativeStore Select.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutCsrIrq HumaDutEdge.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

Local Open Scope Z_scope.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutCsrNormalBuffer HumaDutCsrNormalSlotMux HumaDutCsrNormalSlotFields.
From Huma Require Import HumaDutReadZero HumaDutMatchDecodeBus HumaDutCsrNormalSlotGate HumaDutCsrPathResult HumaDutCsrNormalIssue HumaDutStqFastTypeQBHeldClass HumaDutStqFastTypeQBHeldGap HumaDutExMulMask HumaDutCsrNormalSlotHistory.
Module NpcDeepLdIqSerial.
Import CsrNormalSlotMux CsrNormalSlotFields CsrNormalSlotGate CsrNormalSlotHistory.
Definition taken st := flag st 52768=true /\ flag st 52753=false /\ flag st 56672=false.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma separate : load st=true -> flag st 52741=false.
Proof.
 rewrite (CsrNormalIssue.accepted _ _ H). unfold CsrNormalIssue.handshake. rewrite andb_true_iff,Z.eqb_eq. intros [_ A].
 pose proof (good_tap _ _ H 5 (Tap 16304 165 (Some 0) 395 28)
      ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as V.
 change (pick st 5 (Tap 16304 165 (Some 0) 395 28)) with (incoming st 0 5) in V. rewrite A in V.
 assert (B:rd d st 52740=value 1 0).
 { apply (Frame.compute _ _ H 52740 1 402 350
      (VExprBinOp VBinShr (RV.lit 32 16384) (VExprBinOp VBinMul (tap_expr 5 (Tap 16304 165 (Some 0) 395 28)) (RV.lit 32 1))) _ ltac:(vm_compute;reflexivity)).
   exact (StqFastTypeQBHeldClass.shift d st (RV.lit 32 16384) _ 16384 _ ltac:(split;[lia|reflexivity]) V). }
 rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H 52741 509 439 52775 52740 _ false ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 52775 507 242 ltac:(vm_compute;auto)) B)). apply andb_false_r.
Qed.
Lemma hold a ex b : observed a st -> DutEdge.updates a st ex -> PhysicalGuard.read d st 2 b ->
 occupied ex=true -> load st=false -> ~taken st.
Proof.
  intros J U R Q.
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

  intros No [C [A M]]. destruct b;[|discriminate Q].
  assert (X0:flag st 52778=true).
  { rewrite C,No in Q. destruct (flag st 52778);[reflexivity|discriminate Q]. }
  refine (StqFastTypeQBHeldGap.denied _ _ H (ReadZero.L 52779 356 151) (ReadZero.L 52768 296 94)
   (ReadZero.L 52778 355 260) (ReadZero.L 53296 352 182) (ReadZero.L 53297 296 935) (ExMulMask.gate 53194 2)
   ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
   ltac:(vm_compute;auto) _ _).
  - change (flag st 52779=true). rewrite (ReadRoute.bit_value _ _ _ _ P),C,X0. reflexivity.
  - intros _. pose proof (CsrPathResult.granted _ _ H C A M) as J0.
    unfold ev,ExMulMask.gate,node. cbn [evalExpr]. unfold rd in J0. rewrite J0. reflexivity.
Qed.
End Circuit.
Theorem prior init env s j : DutTrace.legal init env s j -> occupied (fst(s j))=true ->
 forall p,(last_load s j<p<j)%nat -> ~taken (fst(s p)).
Proof.
 induction j as [|j IH];intros L V p P;[lia|].
 cbn [last_load] in P. destruct (load _) eqn:F;[lia|].
 destruct (DutEdge.at_edge _ _ _ _ L) as [a [J U]].
 pose proof (DutEdge.previous _ _ _ _ L) as D.
 destruct (MatchDecodeBus.reset _ _ _ _ D) as [d [H R]].
 destruct (Nat.eq_dec p j) as [->|N];[exact (hold _ _ H _ _ _ J U R V F)|].
 destruct (CsrNormalSlotGate.next _ _ H _ _ _ J U R V) as [_ [[X|X] _]];[congruence|].
 exact (IH D X p ltac:(lia)).
Qed.
End NpcDeepLdIqSerial.
