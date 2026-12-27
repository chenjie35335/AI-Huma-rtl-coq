From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutTrace HumaDutEdge.

Import HumaNative.

From Huma Require Import HumaDutStqStaMode HumaDutWalkNext.

From Huma Require Import HumaDutNpcDeepStaTlbRecord HumaDutNpcDeepStaTlbChannel
 HumaDutPtwNextDrobCheck HumaDutPtwNextDrobStep HumaDutPtwNextDrobHistory HumaDutPtwNextDrobRead
 HumaDutPtwNextDrob HumaDutPtwNextDport HumaDutPipelineSv32Store HumaDutStqStaMode HumaDutCapture
 HumaDutMatchFtqLogic.

Module NpcDeepStaTlbLast.
Import PtwDrobCheck PtwDrobStep PtwDrobHistory.
Lemma head_width k r xs: checks cell ext k r xs=true -> atwidth (head k xs) 130.
Proof.
 destruct xs as [|s xs];[exact (size_ok _ _)|].
 cbn [checks]. rewrite !andb_true_iff. intros [[_ X] _]. exact (width_of _ _ _ (line_ok _ _ _ _ _ X)).
Qed.
Lemma nonzero init env s j q:DutTrace.legal init env s (S j) -> 0<=q<128 ->
 word (fst(s(S j))) (PtwDrobRead.bank q)<>0 -> live (fst(s j)) q.
Proof.
 intros L Q Z0. unfold live. set (e:=slot q). destruct (flag _ _) eqn:T;[|reflexivity].
 exfalso. apply Z0. rewrite <- (index _ Q). fold e.
 pose proof (proved q Q) as C. fold e in C. unfold check in C.
 rewrite !andb_true_iff in C. destruct C as [[[G A] M] X].
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 assert (F: Capture.ff 130 (pin (regq e)) (pin (din e))).
 { split;[reflexivity|]. split;[lia|]. split;[|exact (line_ok _ _ _ _ _ A)].
   split;[exact (width_of _ _ _ (line_ok _ _ _ _ _ M))|reflexivity]. }
 transitivity (word (fst(s j)) (id (din e)));[exact (Capture.capture _ _ _ H U _ _ _ F)|].
 pose proof (tap_bit _ _ H _ _ _ (size_ok _ _ G)) as P. rewrite T in P.
 exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ true 0 _ (line_ok _ _ _ _ _ M)
   ltac:(lia) P ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (head_width _ _ _ X)))).
Qed.
Definition last (s:nat->IFF) j q k port:=
 selected (fst(s k)) q=Some port /\
 forall t,(k<t<j)%nat -> selected (fst(s t)) q=None.
Lemma recover init env s j q k port:DutTrace.legal init env s j -> 0<=q<128 -> (k<j)%nat ->
 word (fst(s j)) (PtwDrobRead.bank q)<>0 -> last s j q k port ->
 last_write s j q k port.
Proof.
 induction j as [|j IH];[lia|]. intros L Q J Z0 [A B].
 pose proof (nonzero _ _ _ _ _ L Q Z0) as V.
 destruct (Nat.eq_dec k j) as [->|K].
 - split;[exact J|]. split;[exact V|]. split;[exact A|intros;lia].
 - assert (N:word (fst(s j)) (PtwDrobRead.bank q)<>0).
   { rewrite <- (index q Q),(edge _ _ _ _ _ L (proved _ Q) V) in Z0.
     destruct (win _ _ _ (B j ltac:(lia))) as [Y|Y];[now rewrite Y in Z0|contradict Y;exact (index _ Q)]. }
   destruct (IH (DutEdge.previous _ _ _ _ L) Q ltac:(lia) N (conj A (fun t (R:(k<t<j)%nat)=>B t ltac:(lia)))) as (_&T&_&W).
   split;[exact J|]. split;[exact T|]. split;[exact A|].
   intros t R. destruct (Nat.eq_dec t j) as [->|D];[exact (conj V (B _ R))|apply W;lia].
Qed.
Lemma forced init env s j i:DutTrace.legal init env s j -> (i<8)%nat ->
 PipelineSv32Store.permit (fst(s j)) i=true -> StqStaMode.direct (fst(s j))=false ->
 PtwDrobRead.same (fst(s j)) i=true /\ word (fst(s j)) (PtwDrobRead.bank (PtwDrob.robno (fst(s j)) i))<>0.
Proof.
 intros L I P M. unfold PipelineSv32Store.permit in P. rewrite M in P.
 assert (X:WalkNext.data (fst(s j)) i<>0).
 { intro T. rewrite T in P. change (false=true) in P. discriminate P. }
 assert (A:PtwDrobRead.same (fst(s j)) i=true).
 { destruct (PtwDrobRead.same _ _) eqn:Y;[reflexivity|].
   destruct (Frame.at_edge _ _ _ _ L) as [d H].
   destruct (PtwDrobRead.routing _ I) as (G & D & _ & R).
   pose proof (tap_bit _ _ H _ _ _ G) as T. unfold PtwDrobRead.same in Y. rewrite Y in T.
   exfalso. apply X. exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false _ 0 R
     ltac:(lia) T (PhysicalPc.get _ _ H _ _ _ _ D) ltac:(split;[lia|reflexivity]))). }
 split;[exact A|]. rewrite <- (PtwDrobRead.delivered _ _ _ _ _ L I A). exact X.
Qed.
Theorem latest init env s j i k n:DutTrace.legal init env s j -> (i<8)%nat -> (k<j)%nat ->
 PipelineSv32Store.permit (fst(s j)) i=true -> StqStaMode.direct (fst(s j))=false ->
 last s j (PtwDrob.robno (fst(s j)) i) k (id (PtwDport.result (NpcDeepStaTlbChannel.channel n))) ->
 NpcDeepStaTlbRecord.origin s j i k n.
Proof.
 intros L I K P M D. destruct (forced _ _ _ _ _ L I P M) as (A&B).
 split;[exact A|]. exact (recover _ _ _ _ _ _ _ L (proj1 (PtwDrob.on_trace _ _ _ _ _ L I)) K B D).
Qed.
End NpcDeepStaTlbLast.
