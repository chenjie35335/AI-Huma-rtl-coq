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
Module NpcDeepStaTlbOrigin.
Import StqStaRequest StqFastTypeQBTarget StqFastTypeQBChoice StqFastTypeQBPort.
Definition port i:=match i with 0=>StqStaStage.p0|1=>StqStaStage.p1|_=>StqStaStage.p2 end.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst(s j).
Hypothesis L:DutTrace.legal init env s j.
Definition direct i:=StqStaReplay.va env s j (port i).
Definition source q v:=(StqFastTypeQBPayloadValid.available st q 21=true /\
 v=StqStaHistory.addr env s j q) \/
 exists i,0<=i<3 /\ selected st i=true /\ word st (id(tag i))=q /\ v=direct i.
Definition detail q v:=(StqFastTypeQBPayloadValid.available st q 21=true /\
 StqFastTypeQBPayloadValid.available st q 11=false /\
 (MemReadyStore.live st q=true /\ StqFastTypeQBPayloadValid.available st q 13=false) /\
 v=StqStaHistory.addr env s j q) \/
 exists i,0<=i<3 /\ selected st i=true /\ word st (id(tag i))=q /\ v=direct i.
Section Comb.
Variable d:State.
Hypothesis H:observed d st.
Definition carries u v a:=exists e f,Select.good d st 1 u (Z.b2z e) /\ Select.good d st 6 v f /\ (e=true -> detail f a).
Lemma off : carries (RV.lit 1 0) (RV.lit 6 0) 0.
Proof. exists false,0. repeat split;try lia;try discriminate;reflexivity. Qed.
Lemma push x y c z u v b a t :
 choice x y c z u v -> Select.good d st 1 c (Z.b2z b) -> at_pin z 6 ->
 (b=true -> detail (word st (id z)) t) -> carries u v a ->
 carries (ref x) (ref y) (if b then t else a).
Proof.
 intros [D F] B S K (e&f&A&G&R). exists (if b then true else e),(if b then word st (id z) else f).
 split.
 - replace (Z.b2z (if b then true else e)) with (if b then 1 else Z.b2z e) by (destruct b;reflexivity).
   exact (pair _ _ H _ _ _ _ _ b 1 _ D ltac:(lia) B ltac:(split;[lia|reflexivity]) A).
 - split;[exact (pair _ _ H _ _ _ _ _ _ _ _ F ltac:(lia) B (full _ _ H _ 6 ltac:(lia) S) G)|].
   destruct b;auto.
Qed.
Lemma completed p a :
 at_pin (address p) 6 -> at_pin (enabled p) 1 ->
 carries (ref (enabled p)) (ref (address p)) a -> flag_of st (enabled p)=true ->
 detail (word st (id (address p))) a.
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
 flag_of st (enabled p)=true -> detail (word st (id (address p))) (request_at env s j (path b)).
Proof.
 intros B p E. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct StqFastTypeQBPort.checked as (Z0&X0&X1&X2&XR&C0&C1&C2).
 assert (D:StqFastTypeQBPort.cert b /\ valid_p p /\ StqFastTypeQBReplay.in_range (path b)).
 { unfold p. destruct B as [-> | [-> | -> ]];destruct StqFastTypeQBTarget.pins as [Z [W R]].
   - exact (conj C0 (conj Z (or_introl eq_refl))).
   - exact (conj C1 (conj W (or_intror (or_introl eq_refl)))).
   - exact (conj C2 (conj R (or_intror (or_intror eq_refl)))). }
 destruct D as [[[U1 [R1 K1]] [[U2 [R2 K2]] [U [Y1 [Y2 Y]]]]] [[S T] A]].
 assert (F:carries d (fall (low (path b)) zero_on 1) (fall (low (path b)) zero_ix 6)
   (if low(path b) && selected st 0 then direct 0 else 0)).
 { unfold fall. destruct (low (path b));[|apply off].
   refine (push d H _ _ _ _ _ _ _ _ _ Z0 (read _ _ H 0 ltac:(lia)) X0 _ (off _)).
   intro V. right. exists 0. split;[lia|exact (conj V (conj eq_refl eq_refl))]. }
 assert (J:forall i k r,0<=i<3 -> act k r i ->
   flag_of st k=true -> detail (word st (id (tag i))) (direct i)).
 { intros i k r I [P [Q W]] V. right. exists i. exact (conj I (conj (aligned _ _ H _ _ _ P Q I W V) (conj eq_refl eq_refl))). }
 pose proof (push _ H _ _ _ _ _ _ _ _ _ Y1 (enabled_bit _ _ H _ U1) X1
    (J 1 _ _ ltac:(lia) (conj U1 (conj R1 K1))) F) as W1.
 pose proof (push _ H _ _ _ _ _ _ _ _ _ Y2 (enabled_bit _ _ H _ U2) X2
    (J 2 _ _ ltac:(lia) (conj U2 (conj R2 K2))) W1) as W2.
 refine (completed _ H p _ S T _ E).
 exact (push _ H _ _ _ _ _ _ _ _ (StqStaHistory.addr env s j (StqStaDeferred.index st)) Y (enabled_bit _ _ H _ U) XR
   (fun V=>or_introl (conj (StqFastTypeQBReplay.accepted _ _ _ _ _ L A V) (conj (NpcDeepStaTlbRetry.accepted _ _ _ _ _ L A V) (conj (NpcDeepStaTlbGuard.accepted _ _ _ _ _ L A V) eq_refl)))) W2).
Qed.
Theorem chosen b : (b=t0 \/ b=t1 \/ b=t2) -> let p:=final b in
 flag_of st (enabled p)=true -> source (word st (id (address p))) (request_at env s j (path b)).
Proof.
 intros B p E. destruct (chosen_detail b B E) as [[A [_ [_ M]]]|D];[left;exact (conj A M)|right;exact D].
Qed.
End Run.
End NpcDeepStaTlbOrigin.

