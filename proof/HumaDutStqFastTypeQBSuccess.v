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

From Huma Require Import HumaDutPriority.

From Huma Require Import HumaDutMatchPath HumaDutMatchReplay HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutSqNextControl.
From Huma Require Import HumaDutStqUpdate.

From Huma Require Import HumaDutSqNextWb.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdEnable.

From Huma Require Import HumaDutStqFastTypeQExact.

From Huma Require Import HumaDutStqFastTypeQPendingTools.
From Huma Require Import HumaDutStqFastTypeQPendingOne.

From Huma Require Import HumaDutStqFastTypeQExact.

From Huma Require Import HumaDutNpcDeepJalFront.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqStaFields HumaDutStqDataIssue.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqStaResult HumaDutStqProtocol
 HumaDutLoadHistory.
From Huma Require Import HumaDutStqFastTypeQBPayloadRoutes.

From Huma Require Import HumaDutStqFastTypeQBReceipt HumaDutStqFastTypeQBPayloadFault
 HumaDutStqFastTypeQBPayloadNotify HumaDutStqFastTypeQBPayloadReady.
From Huma Require Import HumaDutStqFastTypeQBUnited.
Module StqFastTypeQBSuccess.

Import StqFastTypeQPendingTools StqFastTypeQBPayload StqFastTypeQBPayloadAge
 StqFastTypeQBPayloadRoutes StqFastTypeQBPayloadFault StqFastTypeQBPayloadReady.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner StqDataIssue.selected_port.
Lemma earlier start env s k a q :
 DutTrace.legal start env s k -> 0<=q<64 -> (a<k)%nat ->
 SqNextControl.fresh (fst (s a)) q=true ->
 fault (fst (s k)) q=false ->
 pending (fst (s k)) q=true \/ physical (fst (s k)) q=true ->
 exists r v,(a<r<k)%nat /\ StqStaResult.returned env s r q=Some v.
Proof.
 induction k as [|k IH];intros L Q K AL F W;[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as O.
 rewrite (StqFastTypeQPendingOne.next _ _ _ _ _ L Q),(proj2 (StqFastTypeQBPayloadFault.step _ _ _ _ _ L Q)) in W.
 rewrite (proj1 (StqFastTypeQBPayloadFault.step _ _ _ _ _ L Q)) in F.
 unfold SqNextWb.live, done in W. unfold StqFastTypeQBPayloadFault.set in F.
 destruct (SqNextControl.fresh (fst (s k)) q) eqn:Y;[rewrite andb_false_r in W;destruct W;discriminate|].
 assert (J:(a<k)%nat) by (destruct (Nat.eq_dec a k) as [->|Z];[congruence|lia]).
 rewrite orb_false_iff in F.
 destruct (reply (fst (s k)) q) eqn:Z0.
 { rewrite (receipt _ _ _ _ _ O Q) in Z0.
   destruct (StqStaResult.returned env s k q) as [v|] eqn:E;[exists k,v;split;[lia|exact E]|discriminate]. }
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

   rewrite (StqFastTypeQBReceipt.empty _ _ _ H R Q (proj1 F) Prev Av Z0),andb_false_r in W. discriminate. }
 destruct (IH O Q J AL (proj2 F) C) as (r&v&X&E). exists r,v. split;[lia|exact E].
Qed.

Theorem noticed start env s j i a b :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst (s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 LdEnable.trap (fst (s j))=false ->
 StqProtocol.stores (LoadHistory.key (MatchReplay.dispatched s j i))=true ->
 span env s j i a b ->
 fault (fst (s j)) (qid s j i)=false ->
 exists k r v,(a<r<k)%nat /\ (k<j)%nat /\ response env s j i r=Some v /\
 pending (fst (s k)) (qid s j i)=true.
Proof.
 intros L E N F T S0 B V.
 destruct (StqFastTypeQBPayloadNotify.notified _ _ _ _ _ a b L E N F T S0 B) as [k [X H]].
 pose proof (DutEdge.previous _ _ _ _ L) as O.
 set (q:=qid s j i) in *. pose proof (proj1 (held _ _ _ _ _ _ _ O B)) as Q. change (0<=q<64) in Q.
 assert (D:forall t,(k<=t<=j)%nat -> fault (fst (s t)) q=false -> fault (fst (s k)) q=false).
 { intros t [Y Z]. revert Z. induction Y as [|u Y IH];intro Z;[tauto|].
   rewrite (proj1 (StqFastTypeQBPayloadFault.step _ _ _ _ _ (MatchPath.earlier _ _ _ _ (S u) O Z) Q)).
   unfold StqFastTypeQBPayloadFault.set.
   assert (A:SqNextControl.fresh (fst (s u)) q=false) by exact (unchanged _ _ _ _ _ _ B u ltac:(lia)).
   rewrite A,orb_false_iff. intros [_ C]. exact (IH ltac:(lia) C). }
 destruct B as [C [A [W G]]]. unfold qid in q. fold q in W,G.
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ a O ltac:(lia))) as [d M].
 assert (R:SqNextControl.fresh (fst (s a)) q=true).
 { apply (proj2 (StqFastTypeQExact.every _ _ M q Q)). exists b. split;[exact W|].
   intros t K. exact (StqFastTypeQExact.unique _ _ _ _ W K). }
 destruct (earlier _ _ _ _ _ _ (MatchPath.earlier _ _ _ _ k O ltac:(lia)) Q (proj1 X) R
   (D j ltac:(lia) V) (or_introl H)) as [r [v [I J]]].
 exists k,r,v. exact (conj I (conj (proj2 X) (conj J H))).
Qed.
End StqFastTypeQBSuccess.
