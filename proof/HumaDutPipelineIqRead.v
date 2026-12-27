From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutBus HumaDutPriority HumaDutEdge HumaDutGprOrigin
 HumaDutStqFastTypeQNoA HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.
Import Bus.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRob HumaDutWbRobRetained HumaDutWbRobNonzero HumaDutWbRobCommit
 HumaDutLoadCore HumaDutReadZero.
From Huma Require Import HumaDutStqFastTypeQBHeldSelectAlu HumaDutReadZero HumaDutPipelineDelivery
 HumaDutGprIqLayout.
From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprIqGrant HumaDutGprOrigin HumaDutBus.

From Huma Require Import HumaDutPipelineRegisterReference HumaDutStqDataVersion.
From Huma Require Import HumaDutWbRobOrdinary HumaDutEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutCsrPathIqOperandAlu HumaDutPipelineRegisterVersion
 HumaDutNpcDeepLdIqReads HumaDutNpcDeepLdIqNetworks HumaDutNpcDeepLdIqPrf HumaDutWbRobTransition
 HumaDutPipelineWidth HumaDutSequential HumaDutArithmetic HumaDutStqFastTypeQNoA HumaDutSlots
 HumaDutGuard.

From Huma Require Import HumaDutLdEnable HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBHeldSeedOnce
 HumaDutStqFastTypeQBHeldWideTime HumaDutCsrPathIqOperandSent HumaDutCsrPathIqOperandMap
 HumaDutCsrPathIqOperandMask HumaDutCsrPathIqSrcRead HumaDutCsrPathIqOperandIssue
 HumaDutNpcDeepLdIqWakeRead HumaDutNpcDeepLdIqWakeAccount HumaDutAddMove HumaDutNpcDeepLdIqFetch.

From Huma Require Import HumaDutPipelineOperandGrant HumaDutPipelineOperandReference
 HumaDutGprPositiveLookup.
From Huma Require Import HumaDutNpcDeepLdIqFeed.
From Huma Require Import HumaDutNpcDeepLdIqLsuStable.
Module PipelineIqRead.
Section Kind.
Variable prior:(nat->IFF)->nat->nat->nat->nat->Prop.
Hypothesis age:forall s p n u q,prior s p n u q->(0<q<p)%nat.
Import LoadLogic ReadZero WbRob WbRobRetained WbRobNonzero WbRobTransition StqFastTypeQBHeldSelectAlu PipelineRegisterReference.
Definition inputs (s:nat->IFF) k i x :=
 let n:=RobPhysical.index (fst(s k)) i in
 forall t m,allocated_lane s k n t m ->
 forall p,(S(S t)<=p<k)%nat -> clears s p n ->
 forall u,(u<6)%nat -> enabled (fst(s p)) (win u)=true -> rob_idx (fst(s p)) (win u)=Z.of_nat n ->
 forall q, prior s p n u q ->
 GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 forall b,let v:=version (fst(s k)) k i x b in 0<snd v<128 ->
 StqFastTypeQPlain.no_atomic s (S k) /\
 StqFastTypeQBHeldWideTime.pressure s q (snd v) (fst v) /\
 (StqFastTypeQBHeldSeedOnce.pending s q (snd v) \/
  forall h,(S t<=h<q)%nat -> NpcDeepLdIqWakeAccount.response s (S t) (snd v) h q).

Definition extended (s:nat->IFF) k i x :=
 let n:=RobPhysical.index (fst(s k)) i in
 forall t m,allocated_lane s k n t m ->
 forall p,(S(S t)<=p<k)%nat -> clears s p n ->
 forall u,(u<6)%nat -> enabled (fst(s p)) (win u)=true -> rob_idx (fst(s p)) (win u)=Z.of_nat n ->
 forall q, prior s p n u q ->
 GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 forall b,let v:=version (fst(s k)) k i x b in 0<snd v<128 ->
 StqFastTypeQPlain.no_atomic s (S k) /\
 (NpcDeepLdIqLsuStable.stable s (S t) q (snd v) (fst v) \/
 StqFastTypeQBHeldWideTime.pressure s q (snd v) (fst v) /\
 (StqFastTypeQBHeldSeedOnce.pending s q (snd v) \/
  forall h,(S t<=h<q)%nat -> NpcDeepLdIqWakeAccount.response s (S t) (snd v) h q)).

Definition available (s:nat->IFF) k i x :=
 let n:=RobPhysical.index (fst(s k)) i in
 forall t m,allocated_lane s k n t m ->
 forall p,(S(S t)<=p<k)%nat -> clears s p n ->
 forall u,(u<6)%nat -> enabled (fst(s p)) (win u)=true -> rob_idx (fst(s p)) (win u)=Z.of_nat n ->
 forall q, prior s p n u q ->
 GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 forall b,let v:=version (fst(s k)) k i x b in 0<snd v<128 ->
 NpcDeepLdIqNetworks.read (fst(s q)) (snd v)=StqDataVersion.fetch s v.

Definition operands (s:nat->IFF) k p n t m :=
 forall u,(u<6)%nat -> enabled (fst(s p)) (win u)=true -> rob_idx (fst(s p)) (win u)=Z.of_nat n ->
 forall q, prior s p n u q ->
 GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 NpcDeepLdIqFeed.src1 (fst(s q)) u=word (fst(s(S k))) 215200 /\
 NpcDeepLdIqFeed.src2 (fst(s q)) u=word (fst(s(S k))) 215215.
Definition received (s:nat->IFF) k i :=
 let n:=RobPhysical.index (fst(s k)) i in
 forall t m, allocated_lane s k n t m ->
 forall p, (S(S t)<=p<k)%nat -> clears s p n ->
 operands s k p n t m.
Theorem reduce_full init env s k i :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k -> LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 x mod 128=51 -> extended s k i x -> available s k i x.
Proof.
 intros L E R T0 x O D t m A p P Cl u U En Y q Q G b v V.
 destruct (D t m A p P Cl u U En Y q Q G b V) as [N Case].
 pose proof (age _ _ _ _ _ Q) as J.
 assert (T:(S t<q)%nat) by (destruct G as (g&l&h&[T _]&_);lia).
 pose (a:=CsrPathIqOperandMap.src x b).
 assert (B:0<=a<32).
 { unfold a,CsrPathIqOperandMap.src. destruct b;[exact (bitSlice_bounds 20 25 x)|exact (bitSlice_bounds 15 20 x)]. }
 assert (H:v=(if a=?0 then (k,0) else StqDataVersion.version (fst(s k)) k i a))
   by (destruct b;reflexivity).
 destruct (a=?0) eqn:Z;[rewrite H in V;cbn in V;lia|].
 apply Z.eqb_neq in Z. rewrite H in V |- *. fold v in Case. rewrite H in Case.
 pose proof (AddMove.bounded (fst(s k)) k i a) as Time.

 destruct Case as [Early|[W X0]].
 { exact (NpcDeepLdIqLsuStable.read init env s k i t m q a L E (proj1 (RobPhysical.event _ _ _ _ _ L E))
   N A ltac:(lia) T ltac:(lia) V Early). }
 destruct X0 as [Z0|Z0].
 { exact (NpcDeepLdIqFetch.read init env s k i t m q a L E (proj1 (RobPhysical.event _ _ _ _ _ L E))
   N A ltac:(lia) T ltac:(lia) V W Z0). }
 pose proof (DutEdge.previous _ _ _ _ L) as K.

 pose proof (prefix _ _ _ _ q K ltac:(lia)) as Qq.
 pose proof (proj1 (proj2 (PipelineDelivery.resident _ _ _ _ _ _ _ L E R A))) as Win.
 assert (Run:forall v,(S t<=v<q)%nat -> flag (fst(s v)) PhysicalGuard.running=true).
 { intros vv VV. exact (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ vv K ltac:(lia)) (proj1 (Win vv ltac:(lia)))). }
 destruct (PipelineOperandGrant.packet _ _ _ _ _ _ _ L E A T0 ltac:(change (x mod 128<>0);lia)) as [X F].
 assert (Op:GprOriginMatch.insn (WbRobOrdinary.packet s t m) mod 128=51) by (rewrite <-X;exact O).
 destruct (CsrPathIqOperandAlu.issued _ _ _ _ _ _ _ Qq U (proj1 (proj2 A)) Run G Op F) as (r&h&W0&All).

 specialize (All b). cbv zeta in All. rewrite <-X in All. fold x in All.
 rewrite (PipelineRegisterVersion.named _ _ _ _ _ _ _ _ _ x b L E R A W0) in All. fold v in All. rewrite H in All.
 pose proof (proj1 (proj1 (proj2 A))) as M.
 pose proof (proj2 (proj2 (CsrPathIqSrcRead.issued _ _ _ _ _ _ _ Qq M Run G))) as [F1 F2].
 pose proof (CsrPathIqOperandMask.sent _ _ _ _ _ (prefix _ _ _ _ (S t) K ltac:(lia)) M) as Sent.
 pose proof (CsrPathIqOperandSent.both _ _ _ t _ (prefix _ _ _ _ t K ltac:(lia)) M Op F) as Dec.
 change (CsrPathIqOperandMask.decoded (WbRobOrdinary.packet s t m)=(1,1)) in Dec. rewrite Dec in Sent.
 refine (NpcDeepLdIqWakeRead.read init env s k i t m q a (GprIqLayout.arg u) b L E
    (proj1 (RobPhysical.event _ _ _ _ _ L E)) N A ltac:(lia) G _ _ ltac:(lia) V W Z0).
 - destruct b;[exact (eq_trans F2 (f_equal (@snd BinNums.Z BinNums.Z) Sent))|exact (eq_trans F1 (f_equal (@fst BinNums.Z BinNums.Z) Sent))].
 - pose proof (proj1 All) as Tag.
   unfold NpcDeepLdIqPrf.tag,NpcDeepLdIqPrf.part,pick,ReadZero.t in Tag.
   cbn [offset key] in Tag. rewrite (CsrPathIqOperandIssue.lane_id b u U) in Tag.
   destruct b;exact Tag.
Qed.
Lemma include_inputs s k i x : inputs s k i x -> extended s k i x.
Proof.
 intros D t m A p P Cl u U En Y q Q G b v V.
 destruct (D t m A p P Cl u U En Y q Q G b V) as [N W].
 exact (conj N (or_intror W)).
Qed.
Theorem reduce init env s k i :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k -> LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 x mod 128=51 -> inputs s k i x -> available s k i x.
Proof.
 intros L E R T x O D. exact (reduce_full _ _ _ _ _ L E R T O (include_inputs _ _ _ _ D)).
Qed.
Theorem issued init env s k :
 DutTrace.legal init env s (S k) ->
 let i:=Slots.slot (env(S k)) in
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k -> Arithmetic.normal env s k i ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 x mod 128=51 -> available s k i x -> received s k i.
Proof.
 intros L i E R C x O Read t m A p P Cl u U En Y q Q G.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (age _ _ _ _ _ Q) as J.
 pose proof (prefix _ _ _ _ q K ltac:(lia)) as Qq.
 pose proof (proj1 (proj2 (PipelineDelivery.resident _ _ _ _ _ _ _ L E R A))) as Win.
 assert (Run:forall v,(S t<=v<q)%nat -> flag (fst(s v)) PhysicalGuard.running=true).
 { intros v V. exact (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ v K ltac:(lia)) (proj1 (Win v ltac:(lia)))). }
 destruct (PipelineOperandGrant.packet _ _ _ _ _ _ _ L E A (proj1 C) ltac:(change (x mod 128<>0);lia)) as [X F].
 assert (Op:GprOriginMatch.insn (WbRobOrdinary.packet s t m) mod 128=51) by (rewrite <-X;exact O).
 destruct (CsrPathIqOperandAlu.issued _ _ _ _ _ _ _ Qq U (proj1 (proj2 A)) Run G Op F) as (r&h&W&All).
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L R E)) as I. fold i x in I.
 destruct (Arithmetic.facts _ _ _ _ L E C) as (_ & Acc & M & _).
 assert (Enc:GprPositiveLookup.encoding (Sequential.fetch env s k i)) by exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 C)))))).
 assert (Op0:Sequential.fetch env s k i mod 128=51) by now rewrite <-I.
 assert (Pair:forall b:bool,NpcDeepLdIqPrf.source (fst(s q)) b u=word (fst(s(S k))) (if b then 215215 else 215200)).
 { intro b. specialize (All b). cbv zeta in All. rewrite <-X in All. fold x in All.
   rewrite (PipelineRegisterVersion.named _ _ _ _ _ _ _ _ _ x b L E R A W) in All.
   rewrite (proj2 All),(PipelineOperandReference.regpair _ _ _ _ L E Acc M Enc Op0 b).
   fold i. rewrite <-I. destruct (snd (version _ _ _ _ _) =? 0) eqn:Z.
   - unfold StqDataVersion.fetch. rewrite Z. reflexivity.
   - apply (Read t m A p P Cl u U En Y q Q G b). apply Z.eqb_neq in Z.
     assert (B:0<=NpcDeepLdIqPrf.tag (fst(s q)) b u<128).
     { unfold NpcDeepLdIqPrf.tag,NpcDeepLdIqPrf.part,pick,ReadZero.t. cbn [offset].
       destruct b;[exact (bitSlice_bounds 144 151 _)|exact (bitSlice_bounds 151 158 _)]. }
     rewrite (proj1 All) in B. lia. }
 destruct (NpcDeepLdIqReads.pair _ _ _ _ _ Qq U) as [Left Right].
 rewrite Left,Right. exact (conj (Pair false) (Pair true)).
Qed.
End Kind.
End PipelineIqRead.
