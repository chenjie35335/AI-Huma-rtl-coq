From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutInput.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.
Import Bus.

From Huma Require Import HumaDutSqNextControl.
From Huma Require Import HumaDutStqUpdate.

From Huma Require Import HumaDutSqNextWb.

From Huma Require Import HumaDutStqFastTypeQPendingTools.
From Huma Require Import HumaDutStqFastTypeQPendingOne.

From Huma Require Import HumaDutStqStaFields HumaDutStqDataIssue.

From Huma Require Import HumaDutStqFastTypeQBReceipt HumaDutStqFastTypeQBPayloadFault.
From Huma Require Import HumaDutStqFastTypeQBSingleMiss HumaDutStqStaTrMux.
Module StqFastTypeQBSingleReply.
Import StqFastTypeQPendingTools StqFastTypeQBPayloadFault.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner StqDataIssue.selected_port.
Lemma earlier start env s k a q :
 DutTrace.legal start env s k -> 0<=q<64 -> (a<k)%nat ->
 SqNextControl.fresh (fst (s a)) q=true ->
 pending (fst (s k)) q=true \/ physical (fst (s k)) q=true ->
 exists r,(a<r<k)%nat /\ StqStaTrMux.pick (fst(s r)) q<>None.
Proof.
 induction k as [|k IH];intros L Q K AL W;[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as O.
 rewrite (StqFastTypeQPendingOne.next _ _ _ _ _ L Q),(proj2 (StqFastTypeQBPayloadFault.step _ _ _ _ _ L Q)) in W.

 unfold SqNextWb.live, done in W.
 destruct (SqNextControl.fresh (fst (s k)) q) eqn:Y;[rewrite andb_false_r in W;destruct W;discriminate|].
 assert (J:(a<k)%nat) by (destruct (Nat.eq_dec a k) as [->|Z];[congruence|lia]).
 destruct (Frame.at_edge _ _ _ _ O) as [e0 U0].
 destruct (reply (fst (s k)) q) eqn:Z0.
 { exists k. split;[lia|exact (StqFastTypeQBSingleMiss.either _ _ U0 q Q (or_intror Z0))]. }
 destruct (miss (fst (s k)) q) eqn:F.
 { exists k. split;[lia|exact (StqFastTypeQBSingleMiss.either _ _ U0 q Q (or_introl F))]. }
 assert (C:pending (fst (s k)) q=true \/ physical (fst (s k)) q=true).
 { destruct (pending (fst (s k)) q) eqn:Prev;[left;reflexivity|].
   destruct (physical (fst (s k)) q) eqn:Av;[right;reflexivity|].
   destruct W as [W|W];[|rewrite andb_false_r in W;discriminate].
 destruct (DutInput.at_edge _ _ _ _ O) as [d [H [A B]]].
 assert (R:routed d (fst (s k))).
 { intros f p n U. unfold input_at in U.
   destruct (row_at inputs p n) as [[k1 w b a1 e]|] eqn:D;[|contradiction].
   destruct a1;[contradiction|]. change (k1=f) in U. subst f.
   destruct (B _ _ _ D) as [v [_ V]]. eexists. exact (eq_trans (A _ _ _ D) V). }

   rewrite (StqFastTypeQBReceipt.empty _ _ _ H R Q F Prev Av Z0),andb_false_r in W. discriminate. }
 destruct (IH O Q J AL C) as (r&X&E). exists r. split;[lia|exact E].
Qed.
End StqFastTypeQBSingleReply.
