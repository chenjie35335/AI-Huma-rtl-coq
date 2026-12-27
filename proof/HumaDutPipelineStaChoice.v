From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Import Bus.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutStq.

Import Stq StqWrite.

From Huma Require Import HumaDutStqStaRequest.
From Huma Require Import HumaDutStqFastTypeQBReplay.
From Huma Require Import HumaDutStqFastTypeQBTarget.
From Huma Require Import HumaDutStqFastTypeQBChoice.
From Huma Require Import HumaDutStore HumaDutStqFastTypeQBPort HumaDutStqStaHistory HumaDutStqStaStage
 HumaDutStqStaFields HumaDutStqStaDeferred HumaDutReadRoute HumaDutSelect HumaDutStqFastTypeQBPayloadValid.
From Huma Require Import HumaDutNpcDeepStaTlbRetry HumaDutNpcDeepStaTlbGuard HumaDutMemReadyStore.
Module PipelineStaChoice.
Import StqStaRequest StqFastTypeQBTarget StqFastTypeQBChoice StqFastTypeQBPort.
Definition path_at (l:nat):=nth l [t0;t1;t2] t0.
Definition test st b i:=match i with
 | 0=>low (path b)
 | 1=>flag_of st (branch1 (path b))
 | 2=>flag_of st (branch2 (path b))
 | _=>false end.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s j).
Hypothesis L:DutTrace.legal init env s j.
Definition detail b q:=
 (flag_of st (defer (path b))=true /\
  StqFastTypeQBPayloadValid.available st q 21=true /\
  StqFastTypeQBPayloadValid.available st q 11=false /\
  StqFastTypeQBPayloadValid.available st q 13=false) \/
 exists i,0<=i<3 /\ selected st i=true /\ word st (id(tag i))=q /\ test st b i=true.
Section Comb.
Variable ch:bus.
Variable d:State.
Hypothesis H:observed d st.
Definition carries u v:=exists e f,Select.good d st 1 u (Z.b2z e) /\ Select.good d st 6 v f /\ (e=true -> detail ch f).
Lemma off : carries (RV.lit 1 0) (RV.lit 6 0).
Proof. exists false,0. repeat split;try lia;try discriminate;reflexivity. Qed.
Lemma push x y c z u v b :
 choice x y c z u v -> Select.good d st 1 c (Z.b2z b) -> at_pin z 6 ->
 (b=true -> detail ch (word st (id z))) -> carries u v ->
 carries (ref x) (ref y).
Proof.
 intros [D F] B S K (e&f&A&G&R). exists (if b then true else e),(if b then word st (id z) else f).
 split.
 - replace (Z.b2z (if b then true else e)) with (if b then 1 else Z.b2z e) by (destruct b;reflexivity).
   exact (pair _ _ H _ _ _ _ _ b 1 _ D ltac:(lia) B ltac:(split;[lia|reflexivity]) A).
 - split;[exact (pair _ _ H _ _ _ _ _ _ _ _ F ltac:(lia) B (full _ _ H _ 6 ltac:(lia) S) G)|].
   destruct b;auto.
Qed.
Lemma completed p :
 at_pin (address p) 6 -> at_pin (enabled p) 1 ->
 carries (ref (enabled p)) (ref (address p)) -> flag_of st (enabled p)=true ->
 detail ch (word st (id (address p))).
Proof.
 intros S T (e&f&[_ E]&[_ F]&K) V.
 pose proof (ReadRoute.bit_value d st _ e E) as A.
 change (flag_of st (enabled p)=e) in A. rewrite V in A.
 pose proof (proj2 (full d st H _ 6 ltac:(lia) S)) as Y. rewrite F in Y.
 change (NativeStore.value 6 f=NativeStore.value 6 (word st (id (address p)))) in Y.
 inversion Y. subst. auto.
Qed.
End Comb.
Theorem chosen_detail b : (b=t0 \/ b=t1 \/ b=t2) -> let p:=final b in
 flag_of st (enabled p)=true -> detail b (word st (id (address p))).
Proof.
 intros B p E. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct StqFastTypeQBPort.checked as (Z0&X0&X1&X2&XR&C0&C1&C2).
 assert (D:StqFastTypeQBPort.cert b /\ valid_p p /\ StqFastTypeQBReplay.in_range (path b)).
 { unfold p. destruct B as [-> | [-> | -> ]];destruct StqFastTypeQBTarget.pins as [Z [W R]].
   - exact (conj C0 (conj Z (or_introl eq_refl))).
   - exact (conj C1 (conj W (or_intror (or_introl eq_refl)))).
   - exact (conj C2 (conj R (or_intror (or_intror eq_refl)))). }
 destruct D as [[[U1 [R1 K1]] [[U2 [R2 K2]] [U [Y1 [Y2 Y]]]]] [[S T] A]].
 assert (F:carries b d (fall (low (path b)) zero_on 1) (fall (low (path b)) zero_ix 6)).
 { unfold fall. destruct (low (path b)) eqn:E0;[|apply off].
   refine (push b d H _ _ _ _ _ _ _ Z0 (read _ _ H 0 ltac:(lia)) X0 _ (off _ _)).
   intro V. right. exists 0. split;[lia|exact (conj V (conj eq_refl E0))]. }
 assert (J:forall i k r,0<=i<3 -> act k r i -> (flag_of st k=true -> test st b i=true) ->
   flag_of st k=true -> detail b (word st (id (tag i)))).
 { intros i k r I [P [Q W]] Y0 V. right. exists i. exact (conj I (conj (aligned _ _ H _ _ _ P Q I W V) (conj eq_refl (Y0 V)))). }
 pose proof (push b _ H _ _ _ _ _ _ _ Y1 (enabled_bit _ _ H _ U1) X1
    (J 1 _ _ ltac:(lia) (conj U1 (conj R1 K1)) (fun v=>v)) F) as W1.
 pose proof (push b _ H _ _ _ _ _ _ _ Y2 (enabled_bit _ _ H _ U2) X2
    (J 2 _ _ ltac:(lia) (conj U2 (conj R2 K2)) (fun v=>v)) W1) as W2.
 refine (completed b _ H p S T _ E).
 exact (push b _ H _ _ _ _ _ _ _ Y (enabled_bit _ _ H _ U) XR
   (fun V=>or_introl (conj V (conj (StqFastTypeQBReplay.accepted _ _ _ _ _ L A V) (conj (NpcDeepStaTlbRetry.accepted _ _ _ _ _ L A V) (proj2 (NpcDeepStaTlbGuard.accepted _ _ _ _ _ L A V)))))) W2).
Qed.
End Run.
End PipelineStaChoice.
