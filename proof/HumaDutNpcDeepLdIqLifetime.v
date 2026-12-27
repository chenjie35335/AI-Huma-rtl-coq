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

From Huma Require Import HumaDutWbRobRetained.
Import Bus WbRobRetained.
From Huma Require Import HumaDutNpcDeepLdArrival HumaDutLdOwnerHistory.

From Huma Require Import HumaDutNpcDeepLdIqOrigin HumaDutNpcDeepLdIntact HumaDutNpcDeepLdState
 HumaDutStqFastTypeQPlain HumaDutNpcDeepPartGeneration.
Import NpcDeepLdIqOrigin NpcDeepLdIntact NpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepLdIqUnique HumaDutNpcDeepLifeWait.
From Huma Require Import HumaDutNpcDeepLdIqTagStep HumaDutNpcDeepLdIqLive HumaDutNpcDeepLdIqMaskPins
 HumaDutNpcDeepMaskBase.

From Huma Require Import HumaDutPc HumaDutNpcDeepLdIqTag HumaDutNpcDeepLdIqAllow.
From Huma Require Import HumaDutNpcDeepLdIqStage HumaDutNpcDeepLdIqHistory HumaDutPipelineOccupancy.
Module NpcDeepLdIqLifetime.
Import NpcDeepLdIqHistory NpcDeepLdIqStage.
Definition attempt env (s:nat->IFF) t q k m :=
 (S k<t)%nat /\ fired (fst(s k)) m /\ addr (fst(s k)) m=q /\
 valid (fst(s k)) (number (fst(s k)) m) /\
 token s (Nat.pred k) (number (fst(s k)) m) (Nat.pred t) /\
 (forall u,(k<=u<Nat.pred t)%nat -> PipelineOccupancy.running env s u) /\
 DutTrace.signal (env (Nat.pred t)) reset_n_id 1 1.
Lemma narrow env s t q k m : event env s t q k m -> attempt env s t q k m.
Proof. intros [X [Y [Z [_ W]]]]. exact (conj X (conj Y (conj Z W))). Qed.
Theorem held init env s t q k m:DutTrace.legal init env s t -> (0<k)%nat ->
 attempt env s t q k m -> forall a,(k<=a<t)%nat -> intact env s k m a.
Proof.
 intros L K (D&F&_&[P _]&(i&(T&I&N)&W&Y&_)&R&S0) a A.
 set (j:=Nat.pred t) in *.
 pose proof (prefix _ _ _ _ j L ltac:(unfold j;lia)) as Lj.
 destruct (Frame.at_edge _ _ _ _ Lj) as [d H].
 destruct (NpcDeepLdIqLive.popped d _ i H I Y) as (V&G&Z0).
 destruct (Nat.eq_dec a j) as [->|Z].
 - split;[exact S0|]. split;[exact G|]. rewrite Z0. discriminate.
 - assert (Aa:(a<j)%nat) by (unfold j in *;lia).
   destruct (R a ltac:(lia)) as (Ra&Ga&_).
   pose proof (prefix _ _ _ _ a L ltac:(lia)) as La.
   split;[exact (NpcDeepLifeWait.power _ _ _ _ La Ra)|]. split;[exact Ga|].
   intros B M. destruct (Frame.at_edge _ _ _ _ La) as [g X].
   pose proof (NpcDeepLdIqAllow.undisturbed _ _ _ a _ _ Lj Aa I ltac:(intros;apply N;lia) V) as U.
   pose proof (NpcDeepLdIqMaskPins.detected _ _ _ X I U Ga B) as C.
   rewrite (NpcDeepLdIqTag.deps _ _ _ X I),(NpcDeepMaskBase.decode _ _ X) in C.
   set (b:=word (fst(s a)) 236989) in *.
   pose proof (proj1 (PhysicalPc.get g _ X 236989 5 849 1017 ltac:(vm_compute;auto))) as Xb.
   change (0<=b<32) in Xb.
   replace (S (Nat.pred k)) with k in W by lia.
   pose proof (NpcDeepLdIqTag.prior init env s k a m i b La ltac:(lia) I Xb
     ltac:(intros;apply R;lia) ltac:(intros;apply N;lia) F P W M) as E.
   unfold NpcDeepLdIqTagStep.contains in E.
   apply (f_equal (fun z=>Z.testbit z b)) in C. cbn beta in C.
   rewrite Z.land_spec,Z.bits_0,Z.pow2_bits_true,E in C by lia. discriminate.
Qed.
Theorem untouched init env s t q k m:DutTrace.legal init env s t -> (0<k)%nat ->
 event env s t q k m -> forall a,(k<=a<t)%nat -> intact env s k m a.
Proof. intros L K A. exact (held _ _ _ _ _ _ _ L K (narrow _ _ _ _ _ _ A)). Qed.
Definition aligned env s j:=forall t,(0<t<j)%nat -> forall q,0<=q<64 -> request env s t q ->
 forall k i,(0<k)%nat -> event env s t q k i ->
 LdOwnerHistory.latest s t q=Some k /\ NpcDeepLdState.busy (fst(s k)) q=false.
Definition local env s j:=aligned env s j /\ NpcDeepLdIqUnique.isolated s j.
Theorem reduce init env s j:DutTrace.legal init env s j ->
 local env s j -> NpcDeepLdIqUnique.local env s j.
Proof.
 intros L [A B]. split;[|exact B]. intros t T q Q R k i K V.
 destruct (A t T q Q R k i K V) as [Y E]. split;[exact Y|]. split;[exact E|].
 exact (untouched _ _ _ _ _ _ _ (prefix _ _ _ _ t L ltac:(lia)) K V).
Qed.
Theorem fresh init env s j n:DutTrace.legal init env s j ->
 StqFastTypeQPlain.no_atomic s j -> local env s j -> NpcDeepPartGeneration.fresh s j n.
Proof. intros L N A. exact (NpcDeepLdIqUnique.fresh _ _ _ _ _ L N (reduce _ _ _ _ L A)). Qed.
End NpcDeepLdIqLifetime.
