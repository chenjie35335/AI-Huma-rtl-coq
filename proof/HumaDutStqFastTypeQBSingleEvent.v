From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutWbRobRetained.
From Huma Require Import HumaDutPriority.

From Huma Require Import HumaDutMatchPath.
From Huma Require Import HumaDutCsrIrq.
From Huma Require Import HumaDutStqUpdate.

From Huma Require Import HumaDutStqFastTypeQIssue HumaDutStqFastTypeQPlain HumaDutNpc.
From Huma Require Import HumaDutStqFastTypeQOwned.

From Huma Require Import HumaDutStqFastTypeQFree HumaDutMemReadyStore.
From Huma Require Import HumaDutStqFastTypeQWalk.
From Huma Require Import HumaDutStqFastTypeQBalance.

From Huma Require Import HumaDutStqFastTypeQPendingTools.

From Huma Require Import HumaDutStqFastTypeQWalk.
From Huma Require Import HumaDutStqFastTypeQAck HumaDutStqFastTypeQBalance.
From Huma Require Import HumaDutStqFastTypeQFront.

From Huma Require Import HumaDutStqFastTypeQLaunch.

From Huma Require Import HumaDutStqFastTypeQFree.

From Huma Require Import HumaDutStqFastTypeQRReady.

From Huma Require Import HumaDutStqFastTypeQRAll.

From Huma Require Import HumaDutStqFastTypeQRWindow.

From Huma Require Import HumaDutStqFastTypeQRProof.

From Huma Require Import HumaDutStqFastTypeQRReady HumaDutStqFastTypeQRAll
 HumaDutStqFastTypeQRWindow.

From Huma Require Import HumaDutStqFastTypeQBalance HumaDutStqFastTypeQOwned HumaDutStqFastTypeQWalk
 HumaDutStqFastTypeQIssue.

From Huma Require Import HumaDutStqFastTypeQBReleaseControl HumaDutNpcDeepTagUnited
 HumaDutNpcDeepJalFront.
From Huma Require Import HumaDutNpcDeepLifeWait HumaDutCsrIrq.
From Huma Require Import HumaDutStqFastTypeQBPaidResident HumaDutNpcDeepLifeWait.

From Huma Require Import HumaDutStqFastTypeQBPaidSeen.

From Huma Require Import HumaDutNpcDeepLifeWait.

From Huma Require Import HumaDutMatchPath.
From Huma Require Import HumaDutStqFastTypeQBPipeControl HumaDutStqFastTypeQBPaidResident.
From Huma Require Import HumaDutStqFastTypeQBPayload HumaDutStqStaFields HumaDutStqDataIssue.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge.

From Huma Require Import HumaDutStqFastTypeQBPayloadControl.

From Huma Require Import HumaDutStqFastTypeQBPayloadNotify.

From Huma Require Import HumaDutStqFastTypeAmoCause.

From Huma Require Import HumaDutStqFastTypeAmoCause.
From Huma Require Import HumaDutNpcDeepTagUnited HumaDutNpcDeepLifeWait
 HumaDutStqFastTypeQBReleaseControl HumaDutStqFastTypeQBPipeControl HumaDutStqFastTypeAmoCause.
From Huma Require Import HumaDutStqFastTypeQBSingleSurvive HumaDutNpcDeepLifeWait.
From Huma Require Import HumaDutStqFastTypeQBSingleExit HumaDutStqFastTypeQBPaidSeen HumaDutStqFastTypeQBPaidResident HumaDutStqFastTypeQBPayloadNotify HumaDutStqFastTypeQBSingleEarly HumaDutStqFastTypeQPendingTools HumaDutStqFastTypeQAck HumaDutStqFastTypeQLaunch HumaDutStqFastTypeQFront HumaDutStqFastTypeQBSingleSurvive HumaDutNpcDeepLifeWait.
From Huma Require Import HumaDutStqFastTypeQBUnited.
Module StqFastTypeQBSingleEvent.

Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqFastTypeQBPayloadNotify StqFastTypeQPendingTools.
Local Opaque StqUpdate.port_at StqUpdate.all StqStaReplay.winner StqDataIssue.selected_port.
Lemma interval start env s j i a b :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst(s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 (0<a<j)%nat -> StqFastTypeQOwned.packet env s j i a b -> Npc.ty (fst(s j)) i=6 ->
 span env s j i a b.
Proof.
 intros L E N Fetch A B Y. pose proof (DutEdge.previous _ _ _ _ L) as J.
 rename Fetch into U.
 destruct (NpcDeepTagUnited.shared _ _ _ _ J N U) as (D&C0&_).
 pose proof (StqFastTypeQRAll.conserved _ _ _ _ J D N (proj1 (StqFastTypeQRProof.maintained _ _ _ _ J D N C0))) as Ready.
 pose proof (StqFastTypeQRReady.derived _ _ _ _ J D N Ready) as Q.
 pose proof (proj2 (proj2 E)) as V.
 destruct (StqFastTypeQOwned.physical _ _ _ _ _ _ _ J B Y) as [D0 [W _]].
 destruct (StqFastTypeQRReady.prepare _ _ _ _ _ L E D N Ready Q i (le_n _) V a b B W) as (Z&_&X&_).
 pose proof (proj1 B) as C. pose proof (proj1 (proj2 (proj2 B))) as Active.
 destruct (StqFastTypeQBalance.aligned _ _ _ _ _ _ _ _ J C Active W Z X) as [Eq Tr].
 set (q:=StqFastTypeQIssue.index (fst (s a)) b) in *. fold q in D0.  unfold span. rewrite D0.
 assert (Lim:0<=q<64) by (unfold q,StqFastTypeQIssue.index;apply Z.mod_pos_bound;lia).
  split;[exact B|]. split;[exact A|].
 split;[exact (conj Active (conj W eq_refl))|]. intros t Z0. split;[exact (proj1 (proj1 (proj2 C) t Z0))|].
 pose proof (StqFastTypeQWalk.advance _ _ _ _ _ _ _ J C Active W Tr) as G.
 assert (Live:forall x,(a<x<=j)%nat -> MemReadyStore.live (fst (s x)) q=true).
 { intros x Y0. destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ x J ltac:(lia))) as [f F].
   exact (proj2 (StqFastTypeQRWindow.live _ _ _ F Lim) (proj2 (G x Y0))). }
 split;[apply Live;lia|]. intros Z1.
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ t J ltac:(lia))) as [f F].
 exact (StqFastTypeQFree.protected _ _ F (proj1 (G t ltac:(lia))) _ Lim (Live t ltac:(lia))).
Qed.
Lemma past start env s j i a b :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst(s j)) i ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 span env s j i a b -> Npc.ty (fst(s j)) i=6 -> CsrIrq.taken (fst(s j))=false ->
 exists k,(a<k<j)%nat /\ pending (fst (s k)) (qid s j i)=true.
Proof.
 intros L E N Fetch [P [A _]] K T.
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 rename Fetch into U.
 destruct (NpcDeepTagUnited.shared _ _ _ _ J N U) as (D&C0&_).
 pose proof (StqFastTypeQRAll.conserved _ _ _ _ J D N (proj1 (StqFastTypeQRProof.maintained _ _ _ _ J D N C0))) as Ready.
 pose proof (StqFastTypeQRReady.derived _ _ _ _ J D N Ready) as Q.
 destruct (StqFastTypeQOwned.physical _ _ _ _ _ _ _ J P K) as [X [W _]].
 pose proof (StqFastTypeQLaunch.reduce _ _ _ _ _ L E D N (StqFastTypeQRReady.prepare _ _ _ _ _ L E D N Ready Q)) as R.
 destruct (R i (le_n _) (proj2 (proj2 E)) a b P W) as (I&Z0&M&V).
 pose proof (proj1 P) as C. pose proof (proj1 (proj2 P)) as F. pose proof (proj1 (proj2 (proj2 P))) as Y.
 destruct (StqFastTypeQBalance.aligned _ _ _ _ _ _ _ _ J C Y W I M) as [G B].
 destruct (found _ _ _ _ _ _ _ L E (le_n _) T K C F Z0)
  as (k & p & J0 & S1 & Z & H).
 pose proof (StqFastTypeQFront.separation _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ a J ltac:(lia)) (proj1 A) F V) as V0.
 pose proof (StqFastTypeQAck.identify _ _ _ _ _ _ _ _ _ J P J0 W B V0 S1 H) as Z1.
 exists k. split;[exact J0|]. unfold qid. rewrite X,<- Z1. exact Z.
Qed.

Theorem event start env s q n t k i :
 DutTrace.legal start env s (S q) -> StqFastTypeQPlain.no_atomic s q -> StqFastTypeQBUnited.pending env s q ->
 StqFastTypeQBSingleExit.retired env s q n (S t) k ->
 (k<8)%nat -> StqFastTypeAmoCause.dispatched (fst(s(S t))) i k ->
 exists h,span env s q h (S t) k /\ StqFastTypeQBPayloadControl.present (sta env s q h) (S t) q.
Proof.
 intros L N F (h&E&<-&Z&B) K I. pose proof (DutEdge.previous _ _ _ _ L) as J.
 pose proof (proj1 (StqFastTypeQBSingleSurvive.branch _ _ _ _ J N F)) as D.
 destruct (StqFastTypeQOwned.selected _ _ _ _ _ h L E D (le_n _)) as (a&b&A&P).
 destruct (StqFastTypeQBPaidSeen.unique _ _ _ _ _ _ _ _ _ J B (StqFastTypeQBPaidResident.location _ _ _ _ _ _ _ J P)) as [<- <-].
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) J ltac:(lia))) as [d H].
 destruct (StqFastTypeQIssue.issue _ _ _ _ H K I) as (Y0&W&[Y|Y]&_).
 2:{ exfalso. exact (N _ _ A Y0 W Y). }
 assert (V:Npc.ty (fst(s q)) h=6).
 { rewrite (proj1 (proj2 (proj2 (proj2 (proj2 P))))). exact Y. }
 pose proof (interval _ _ _ _ _ _ _ L E N F A P V) as C.
 exists h. split;[exact C|].
 destruct (Frame.at_edge _ _ _ _ J) as [g G].
 destruct (past _ _ _ _ _ _ _ L E N F C V (NpcDeepLifeWait.no_irq _ _ G Z)) as (r&R&U).
 exact (StqFastTypeQBSingleEarly.before _ _ _ _ _ _ _ _ J C R U).
Qed.
End StqFastTypeQBSingleEvent.
