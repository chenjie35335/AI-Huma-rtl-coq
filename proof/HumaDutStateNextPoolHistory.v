From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
Local Open Scope Z_scope.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
From Huma Require Import HumaDutResetZero.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
From Huma Require Import HumaDutResetEval HumaDutResetRows HumaDutInitialBoot HumaDutEdge HumaDutExDivTrace HumaDutLoadCore.
From Huma Require Import HumaDutStateNextSeedRows HumaDutStateNextArray HumaDutStateNextWindow
 HumaDutStateNextDepth HumaDutStateNextReuse HumaDutResetPropagate HumaDutPack
 HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutEdgeRetire.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutStateNextSeed.
From Huma Require Import HumaDutStateNextPool HumaDutSelect HumaDutStqWrite.
From Huma Require Import HumaDutStateNextPoolStep HumaDutWbRobRetained.
Module StateNextPoolHistory.
Import Bus LoadLogic StateNextPool StateNextWindow StateNextReuse.
Definition write_back env (s:nat->IFF) a v k :=
 ExDivTrace.rst env k=true /\ flag (fst (s k)) (enable a)=true /\
 word (fst (s k)) (update a)=v.
Definition seed env a v k :=
 (ExDivTrace.rst env k=false /\ v=(if a<?95 then a+33 else 0)).
Definition kept env (s:nat->IFF) a k p :=
 forall u,(k<u<p)%nat -> ExDivTrace.rst env u=true /\ flag (fst (s u)) (enable a)=false.
Definition last env s a v p k :=
 (k<p)%nat /\ (seed env a v k \/ write_back env s a v k) /\ kept env s a k p.
Lemma latest start env s p a v :
 DutTrace.legal start env s p -> (0<p)%nat -> 0<=a<128 ->
 StateNextArray.data (fst (s p)) a=v -> exists k,last env s a v p k.
Proof.
 induction p as [|p IH];intros L P A E;[lia|].
 rewrite (StateNextPoolStep.on_trace _ _ _ _ _ L A) in E.
 destruct (ExDivTrace.rst env p) eqn:B.
 - unfold StateNextPoolStep.slot_value in E. destruct (flag _ _) eqn:W.
   + exists p. split;[lia|]. split;[right;exact (conj B (conj W E))|intros u U;lia].
   + assert (T:(0<p)%nat).
     { destruct p;[|lia]. destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & R & _).
       unfold ExDivTrace.rst,flag,word in B. rewrite (proj2 R) in B. discriminate. }
     destruct (IH (DutEdge.previous _ _ _ _ L) T A E) as [k [K [D H]]].
     exists k. split;[lia|]. split;[exact D|]. intros u U.
     destruct (Nat.eq_dec p u) as [->|N];[exact (conj B W)|apply H;lia].
 - exists p. split;[lia|]. split;[left;now split|intros u U;lia].
Qed.
Lemma replay start env s p a v k :
 DutTrace.legal start env s p -> 0<=a<128 -> last env s a v p k ->
 StateNextArray.data (fst (s p)) a=v.
Proof.
 induction p as [|p IH];intros L A [K [D H]];[lia|].
 rewrite (StateNextPoolStep.on_trace _ _ _ _ _ L A).
 destruct (Nat.eq_dec k p) as [->|N].
 - destruct D as [[B R]|[B [T R]]];rewrite B;[now symmetry|].
   unfold StateNextPoolStep.slot_value. now rewrite T.
 - destruct (H p ltac:(lia)) as [B T]. rewrite B.
   unfold StateNextPoolStep.slot_value. rewrite T. apply (IH (DutEdge.previous _ _ _ _ L) A).
   split;[lia|]. split;[exact D|intros u U;apply H;lia].
Qed.
Lemma unique env s a v w p k l : last env s a v p k -> last env s a w p l ->
 k=l /\ v=w.
Proof.
 intros [K [D H]] [L [G R]].
 assert (E:k=l).
 { destruct (Nat.lt_trichotomy k l) as [B|[B|B]];[|exact B|].
   - destruct (H l ltac:(lia)) as [X Y]. destruct G as [[M _]|[_ [M _]]];congruence.
   - destruct (R k ltac:(lia)) as [X Y]. destruct D as [[M _]|[_ [M _]]];congruence. }
 subst l. split;[reflexivity|].
 destruct G as [[M Q]|[M [_ Q]]],D as [[B V]|[B [_ V]]];congruence.
Qed.
Definition pair env s a b v p q :=
 exists k l,last env s a v p k /\ last env s b v q l /\
   (write_back env s a v k \/ write_back env s b v l).
Theorem collision start env s a b v p q :
 DutTrace.legal start env s p -> DutTrace.legal start env s q ->
 (0<p)%nat -> (0<q)%nat -> 0<=a<128 -> 0<=b<128 -> a<>b -> v<>0 ->
 (StateNextArray.data (fst (s p)) a=v /\ StateNextArray.data (fst (s q)) b=v <->
  pair env s a b v p q).
Proof.
 intros L M P Q A B D Z. split.
 - intros [X Y]. destruct (latest _ _ _ _ _ _ L P A X) as [k H].
   destruct (latest _ _ _ _ _ _ M Q B Y) as [l G].
   exists k,l. split;[exact H|]. split;[exact G|].
   destruct H as [_ [[[_ T]|T] _]];[|now left]. destruct G as [_ [[[_ U]|U] _]];[|now right].
   destruct (a<?95),(b<?95);lia.
 - intros (k & l & H & G & _). exact (conj (replay _ _ _ _ _ _ _ L A H) (replay _ _ _ _ _ _ _ M B G)).
Qed.
Definition alias env (s:nat->IFF) p v :=
 let st:=fst (s p) in
 exists k l,(k<8)%nat /\ (l<8)%nat /\
 Z.of_nat k < StateNextDepth.depth st /\ Z.of_nat l < StateNextDepth.depth st /\
 address st k <> address st l /\ pair env s (address st k) (address st l) v p p.
Theorem precise start env s p v : DutTrace.legal start env s p ->
 (0<p)%nat -> v<>0 -> (duplicated (fst (s p)) v <-> alias env s p v).
Proof.
 intros L P V. split;intros (k & l & K & J & A & B & D & E);exists k,l;
  refine (conj K (conj J (conj A (conj B (conj D _))))).
 - apply (proj1 (collision _ _ _ _ _ _ _ _ L L P P (Z.mod_pos_bound _ 128 ltac:(lia))
    (Z.mod_pos_bound _ 128 ltac:(lia)) D V)). destruct E;split;now symmetry.
 - destruct (proj2 (collision _ _ _ _ _ _ _ _ L L P P (Z.mod_pos_bound _ 128 ltac:(lia))
    (Z.mod_pos_bound _ 128 ltac:(lia)) D V) E). split;now symmetry.
Qed.
End StateNextPoolHistory.
