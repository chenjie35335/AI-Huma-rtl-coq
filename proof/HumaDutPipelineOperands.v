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
From Huma Require Import HumaDutPipelineAluEffect HumaDutPipelineAluReplay
 HumaDutStqFastTypeQBHeldRelay HumaDutExAlu.
Module PipelineOperands.
Import LoadLogic ReadZero WbRob WbRobRetained WbRobNonzero WbRobTransition StqFastTypeQBHeldSelectAlu PipelineRegisterReference.
Definition grants (rel:Z->Z->Prop) (s:nat->IFF) k i :=
 let n:=RobPhysical.index (fst(s k)) i in
 forall t m, allocated_lane s k n t m ->
 forall p, (S(S t)<=p<k)%nat -> clears s p n ->
 forall u,(u<6)%nat -> enabled (fst(s p)) (win u)=true -> rob_idx (fst(s p)) (win u)=Z.of_nat n ->
 forall q, StqFastTypeQBHeldRelay.prior s p n u q ->
 GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 rel (NpcDeepLdIqFeed.src1 (fst(s q)) u) (NpcDeepLdIqFeed.src2 (fst(s q)) u) /\
 rel (word (fst(s(S k))) 215200) (word (fst(s(S k))) 215215).
Theorem issued init env s k (rel:Z->Z->Prop) :
 DutTrace.legal init env s (S k) ->
 let i:=Slots.slot (env(S k)) in
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k -> Arithmetic.normal env s k i ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 x mod 128=51 -> (forall read:nat*Z->Z,
 (forall a,snd a=0 -> read a=0) ->
 (forall v w,snd v=snd w -> StqDataVersion.fetch s v=StqDataVersion.fetch s w -> read v=read w) ->
 rel (read (version (fst(s k)) k i x false)) (read (version (fst(s k)) k i x true))) ->
 let n:=RobPhysical.index (fst(s k)) i in
 forall t m, allocated_lane s k n t m ->
 forall p, (S(S t)<=p<k)%nat -> clears s p n ->
 forall u,(u<6)%nat -> enabled (fst(s p)) (win u)=true -> rob_idx (fst(s p)) (win u)=Z.of_nat n ->
 forall q, (0<q<p)%nat ->
 GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 rel (NpcDeepLdIqFeed.src1 (fst(s q)) u) (NpcDeepLdIqFeed.src2 (fst(s q)) u) /\
 rel (word (fst(s(S k))) 215200) (word (fst(s(S k))) 215215).

Proof.
 intros L i E R C x O Read n t m A p P Cl u U En Y q Q G.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof Q as J.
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
 set (physical:=fun a:nat*Z=>if snd a=?0 then 0 else NpcDeepLdIqNetworks.read (fst(s q)) (snd a)).
 assert (Pair:forall b:bool,
   NpcDeepLdIqPrf.source (fst(s q)) b u=physical (version (fst(s k)) k i x b) /\
   word (fst(s(S k))) (if b then 215215 else 215200)=StqDataVersion.fetch s (version (fst(s k)) k i x b)).
 { intro b. specialize (All b). cbv zeta in All. rewrite <-X in All. fold x in All.
   rewrite (PipelineRegisterVersion.named _ _ _ _ _ _ _ _ _ x b L E R A W) in All.
   split;[exact (proj2 All)|]. rewrite (PipelineOperandReference.regpair _ _ _ _ L E Acc M Enc Op0 b).
   fold i. now rewrite <-I. }
 destruct (NpcDeepLdIqReads.pair _ _ _ _ _ Qq U) as [Left Right].
 destruct (Pair false) as [PF RF]. destruct (Pair true) as [PT RT].
 rewrite Left,Right,PF,PT. cbn beta iota in RF,RT. rewrite RF,RT. split.
 - apply Read;unfold physical;intros;congruence || (rewrite H;reflexivity).
 - apply Read;[intros a Z;unfold StqDataVersion.fetch;rewrite Z;reflexivity|auto].
Qed.
Theorem operands init env s k (rel:Z->Z->Prop) :
 DutTrace.legal init env s (S k) ->
 let i:=Slots.slot (env(S k)) in
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k -> Arithmetic.normal env s k i ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 x mod 128=51 -> (forall read:nat*Z->Z,
 (forall a,snd a=0 -> read a=0) ->
 (forall v w,snd v=snd w -> StqDataVersion.fetch s v=StqDataVersion.fetch s w -> read v=read w) ->
 rel (read (version (fst(s k)) k i x false)) (read (version (fst(s k)) k i x true))) ->
 grants rel s k i.
Proof.
 intros L i E R C x O Read t m A p P Cl u U En Y q Q G.
 exact (issued _ _ _ _ rel L E R C O Read t m A p P Cl u U En Y q (proj1 Q) G).
Qed.

From Huma Require Import HumaDutPc HumaDutFrame.
Lemma bounded init env s k i rel:
 DutTrace.legal init env s (S k) -> grants rel s k i ->
 grants (fun a b=>0<=a<2^32 /\ rel a b) s k i.
Proof.
 intros L D t m A p P Cl u U En Y q Q G.
 destruct (D t m A p P Cl u U En Y q Q G) as [X Z].
 pose proof (proj1 Q) as J.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ q (DutEdge.previous _ _ _ _ L) ltac:(lia))) as [d H].
 destruct (Frame.at_edge _ _ _ _ L) as [e I].
 destruct (NpcDeepLdIqFeed.cert _ U) as (_&_&_&_&B&_).
 split;split;[exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ B))|exact X|
 exact (proj1 (PhysicalPc.get _ _ I 215200 32 826 228 ltac:(vm_compute;auto)))|exact Z].
Qed.
End PipelineOperands.
