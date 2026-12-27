From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

Import LoadLogic.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutNpcDeepLdGate HumaDutStq HumaDutNpcBankCheck.
From Huma Require Import HumaDutNpcDeepLdEval.
From Huma Require Import HumaDutNpcDeepLdWires.
From Huma Require Import HumaDutPipelineWriteDc HumaDutNpcDeepLdKeep.

From Huma Require Import HumaDutReadRoute HumaDutNpcDeepLdFlush HumaDutPipelineWriteReply.
Import ReadZero NpcBankCheck NpcDeepLdEval NpcDeepLdWires NpcDeepLdKeep PipelineWriteDc.
From Huma Require Import HumaDutPipelineWriteParkPins.
Import NpcDeepLdGate PipelineWriteParkPins.
Local Opaque NpcDeepLdGate.route NpcDeepLdWires.wires PipelineWriteParkPins.pin.

From Huma Require Import HumaDutPipelineWriteParkData HumaDutPipelineWriteParkState
 HumaDutPipelineWriteRows HumaDutPipelineWriteMixed HumaDutPipelineWriteFault
 HumaDutPipelineWriteDcl HumaDutNpcDeepLdState HumaDutEdge HumaDutTrace.


From Huma Require Import HumaDutPipelineEpochGate HumaDutPipelineLoadSelect HumaDutPipelineLoadWordPins
 HumaDutPipelineLoadRawPins HumaDutPipelineWriteReplyPins HumaDutPipelineWriteParkHit HumaDutPipelineWriteClass.
Module PipelineEpochWinner.
Definition winner st q l:=(14<=l<18)%nat /\ PipelineLoadSelect.selected st q l /\
 PipelineWriteDcl.returned st q l /\ PipelineWriteFault.current st q l=true /\
 word st (id (PipelineLoadWordPins.y (PipelineLoadWordPins.row q)))=word st (id (PipelineLoadRawPins.port l)).
Theorem priority init env s j q:DutTrace.legal init env s (S j) -> 0<=q<64 ->
 state (fst(s(S j))) q=9 -> flag (fst(s j)) (PipelineWriteRows.bank true q)=true ->
 exists l,winner (fst(s j)) q l /\
 (forall i,(14<=i<18)%nat -> PipelineWriteDcl.returned (fst(s j)) q i -> (i<=l)%nat).
Proof.
 intros L Q V B.
 destruct (Stq.on_trace _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (d&H&U).
 assert (E:PipelineWriteDc.returned (fst(s j)) q=true).
 { rewrite (proj2 (PipelineWriteMixed.aligned _ Q)) in B. exact B. }
 assert (X:word (fst(s j)) (id (wires q 49%nat))=1).
 { destruct (Z.eq_dec (word (fst(s j)) (id (wires q 49%nat))) 1) as [X|X];[exact X|].
   pose proof (PipelineWriteParkHit.miss _ _ _ H Q E X) as Y.
   pose proof (PipelineWriteParkData.blocked _ _ _ H U Q Y (PipelineWriteParkState.blocked _ _ _ H Q Y)) as W.
   assert (R:NpcDeepLdState.busy (fst(s(S j))) q=true) by (unfold NpcDeepLdState.busy;unfold state in V;rewrite V;reflexivity).
   pose proof (proj2 (NpcDeepLdState.step _ _ _ _ _ L Q R)) as Z.
   change (state (fst(s(S j))) q=word (fst(s j)) (id (incoming q))) in Z.
   rewrite (NpcDeepLdFlush.forward _ _ H _ Q),V in Z. contradiction (W (eq_sym Z)). }

 destruct (PipelineLoadSelect.match_slot _ _ _ H Q E) as (l&I&Sel&Y).
 rewrite <- (proj1 (PipelineWriteReplyPins.verified _ Q)) in X.
 pose proof (PipelineEpochGate.replay _ _ _ 17%nat l H Q ltac:(lia) Sel X) as P.
 exists l. split.
 - split;[exact I|]. split;[exact Sel|]. destruct Sel as [[F [T [A J]]] _].
   split;[exact (conj F (conj T (conj P (conj A B))))|].
   exact (conj (proj2 (Z.eqb_eq _ _) J) Y).
 - intros i J D. destruct (le_dec i l) as [W|W];[exact W|].
   pose proof (PipelineEpochGate.open_ _ _ _ _ H Q J D) as G.
   rewrite (proj2 (proj2 Sel) i ltac:(lia)) in G. discriminate.
Qed.
Definition hazard st q i l:=(14<=i<l)%nat /\ PipelineWriteDcl.returned st q i /\
 PipelineWriteFault.current st q i=false /\ winner st q l.
Lemma choose init env s j q i l:DutTrace.legal init env s (S j) -> 0<=q<64 ->
 state (fst(s(S j))) q=9 -> PipelineWriteClass.mixed (fst(s j)) q i l ->
 exists z p,(z=i \/ z=l) /\ hazard (fst(s j)) q z p.
Proof.
 intros L Q V [[[I [J D]] [A B]] F].
 destruct (priority _ _ _ _ _ L Q V (proj2 (proj2 (proj2 (proj2 A))))) as (p&W&R).
 pose proof W as (_&_&_&C&_).
 destruct (PipelineWriteFault.current (fst(s j)) q i) eqn:U.
 - exists l,p. split;[auto|]. pose proof (R l J B) as K.
   assert (l<>p) by (intros ->;congruence).
   split;[lia|]. split;[assumption|]. split;[destruct (PipelineWriteFault.current _ _ l);congruence|exact W].
 - exists i,p. split;[auto|]. pose proof (R i I A) as K.
   assert (i<>p) by (intros ->;congruence).
   split;[lia|auto].
Qed.
End PipelineEpochWinner.
