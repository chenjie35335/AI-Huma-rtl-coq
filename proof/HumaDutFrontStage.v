From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutMatchHold HumaDutMatchFront HumaDutEdge HumaDutPipeline HumaDutWbRobRetained.
From Huma Require Import HumaDutLoadCore.
Import MatchFront LoadLogic.
Module FrontStage.
Definition stalled (env:nat->State) s j :=
 flag (env j) 2=true /\ MatchHold.ready (cycle s (S j))=false.
Definition window env s j u b :=
 (b<=j)%nat /\ MatchHold.ready (cycle s b)=true /\ transfer s b=Sent u /\
 forall a,(b<=a<j)%nat -> stalled env s a.
Lemma locate env s j u : allocation env s j=Sent u -> exists b,window env s j u b.
Proof.
 induction j as [|j IH];intro A;cbn [allocation] in A.
 - destruct (MatchHold.ready (cycle s 0)) eqn:R;[|discriminate].
   exists 0%nat. repeat split;auto;lia.
 - destruct (MatchHold.ready (cycle s (S j))) eqn:R.
   + exists (S j). unfold window. repeat split;auto;lia.
   + destruct (flag (env j) 2) eqn:Y;[|discriminate].
     destruct (IH A) as (b&B&H&T&F). exists b. split;[lia|].
     split;[exact H|]. split;[exact T|]. intros a J.
     destruct (Nat.eq_dec a j) as [->|N];[exact (conj Y R)|apply F;lia].
Qed.
Theorem replay {A:Type} init env s j u b (data:nat->A) :
 DutTrace.legal init env s j -> window env s j u b ->
 (forall a,DutTrace.legal init env s (S a) -> stalled env s a -> data (S a)=data a) ->
 data j=data b.
Proof.
 intros L (B&_&_&F) E.
 exact (Pipeline.stable eq (@eq_refl A) (@eq_trans A) (DutTrace.legal init env s)
  data (stalled env s) (DutEdge.previous _ _ _) E b j L B F).
Qed.
Theorem project {A:Type} init env s j u (data:nat->A) (expected:A) :
 DutTrace.legal init env s j -> allocation env s j=Sent u ->
 (forall b,DutTrace.legal init env s b -> MatchHold.ready (cycle s b)=true ->
   transfer s b=Sent u -> data b=expected) ->
 (forall a,DutTrace.legal init env s (S a) -> stalled env s a -> data (S a)=data a) ->
 data j=expected.
Proof.
 intros L X Now Hold. destruct (locate _ _ _ _ X) as [b W].
 rewrite (replay _ _ _ _ _ _ data L W Hold).
 destruct W as (J&R&T&_). exact (Now b (WbRobRetained.prefix _ _ _ _ b L J) R T).
Qed.
End FrontStage.
