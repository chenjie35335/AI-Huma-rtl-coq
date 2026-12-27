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
From Huma Require Import HumaDutWbRobRetained HumaDutWbRobNonzero HumaDutWbRobCommit HumaDutLoadCore
 HumaDutReadZero.
From Huma Require Import HumaDutReadZero HumaDutPipelineDelivery HumaDutGprIqLayout.
From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutGprIqGrant HumaDutGprOrigin HumaDutBus.

From Huma Require Import HumaDutPipelineRegisterReference HumaDutStqDataVersion.
From Huma Require Import HumaDutWbRobOrdinary HumaDutEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutCsrPathIqOperandImmediate HumaDutPipelineRegisterVersion
 HumaDutNpcDeepLdIqReads HumaDutNpcDeepLdIqNetworks HumaDutNpcDeepLdIqPrf HumaDutPipelineWidth
 HumaDutSequential HumaDutArithmetic HumaDutStqFastTypeQNoA HumaDutSlots HumaDutGuard.
From Huma Require Import HumaDutPipelineOperandReference HumaDutGprPositiveLookup HumaDutNpcDeepLdIqFeed
 HumaDutRobDonePort HumaDutGprLastOp HumaDutStqWrite HumaDutLdEnable HumaDutStqFastTypeRetire HumaDutGprPositive
 HumaDutStqFastTypeQBDVersion HumaDutAddMove HumaDutCsrPathIqOperandMap.
Module PipelineOperandGrant.
Import LoadLogic ReadZero WbRobRetained WbRobNonzero PipelineRegisterReference.
Lemma packet start env s k i t m :
 DutTrace.legal start env s (S k) ->
 Priority.event (env k) (env (S k)) (fst (s k)) i ->
 WbRobNonzero.allocated_lane s k (RobPhysical.index (fst (s k)) i) t m ->
 let z:=GprOrigin.source s k i in let x:=GprOriginMatch.insn z in
 LdEnable.trap (fst (s k))=false -> x mod 128<>0 -> z=WbRobOrdinary.packet s t m /\ StqWrite.cut (WbRobOrdinary.packet s t m) 8 1=0.
Proof.
 intros L E A z x T K.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I & V & _).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (Z:z<>0) by (intro X;unfold x in K;rewrite X in K;apply K;reflexivity).
 pose proof (GprLastOp.allocated _ _ _ _ (RobPhysical.index (fst (s k)) i) _ _ P
    (proj1 (RobPort.coordinates _ _ V I)) A Z) as X.
 pose proof (StqFastTypeRetire.clean _ _ _ _ _ L I E T) as F.
 assert (Y:StqWrite.cut z 8 1=0) by exact (GprPositive.no_fault _ _ _ _ _ P I F).
 change (z=WbRobOrdinary.packet s t m) in X.
 rewrite <- X. exact (conj eq_refl Y).
Qed.

Definition available (s:nat->IFF) k i q x :=
 let v:=AddMove.version (fst(s k)) k i x in
 0<snd v<128 -> NpcDeepLdIqNetworks.read (fst(s q)) (snd v)=StqDataVersion.fetch s v.
Theorem issued init env s k t m q u:
 DutTrace.legal init env s (S k) ->
 let i:=Slots.slot (env(S k)) in
 Priority.event (env k) (env(S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k -> Arithmetic.normal env s k i ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 allocated_lane s k (RobPhysical.index (fst(s k)) i) t m ->
 (q<k)%nat -> (u<6)%nat -> GprIqGrant.route s t m q (GprIqLayout.arg u) ->
 (x mod 128=19 \/ x mod 128=23 \/ x mod 128=55) ->
 (x mod 128=19 -> available s k i q x) ->
 NpcDeepLdIqFeed.src1 (fst(s q)) u=(if x mod 128=?19 then word (fst(s(S k))) 215200 else 0) /\
 NpcDeepLdIqFeed.src2 (fst(s q)) u=0.
Proof.
 intros L i E R C x A J U G O Read.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (prefix _ _ _ _ q K ltac:(lia)) as Qq.
 pose proof (proj1 (proj2 (PipelineDelivery.resident _ _ _ _ _ _ _ L E R A))) as Win.
 assert (Run:forall v,(S t<=v<q)%nat -> flag (fst(s v)) PhysicalGuard.running=true).
 { intros v V. exact (WbRobCommit.running _ _ _ _ (prefix _ _ _ _ v K ltac:(lia)) (proj1 (Win v ltac:(lia)))). }
 destruct (packet _ _ _ _ _ _ _ L E A (proj1 C) ltac:(change (x mod 128<>0);lia)) as [X F].
 destruct (NpcDeepLdIqReads.pair _ _ _ _ _ Qq U) as [Left Right].
 rewrite Left,Right. pose proof O as Op. unfold x in Op. rewrite X in Op.
 destruct O as [O|O].
 2:{ replace (x mod 128=?19) with false by (symmetry;apply Z.eqb_neq;lia).
     unfold x in O. rewrite X in O.
     exact (CsrPathIqOperandImmediate.upper _ _ _ _ _ _ _ Qq U (proj1 (proj2 A)) Run G O F). }
 destruct (CsrPathIqOperandImmediate.issued _ _ _ _ _ _ _ Qq U (proj1 (proj2 A)) Run G Op F)
    as (r&h&W&Tag&Y&All).
 rewrite <-X in Tag,All. fold x in Tag,All.
 unfold CsrPathIqOperandImmediate.register in Tag,All. rewrite O in Tag,All |- *.
 change (NpcDeepLdIqPrf.tag (fst(s q)) false u=StqFastTypeQBDVersion.read_at (fst(s h)) m (CsrPathIqOperandMap.src x false)) in Tag.
 rewrite (PipelineRegisterVersion.named _ _ _ _ _ _ _ _ _ x false L E R A W) in Tag.
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L R E)) as I. fold i x in I.
 destruct (Arithmetic.facts _ _ _ _ L E C) as (_&Acc&M&_).
 assert (Enc:GprPositiveLookup.encoding (Sequential.fetch env s k i)) by (exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 C))))))).
 split;[|exact Y].
 change (NpcDeepLdIqPrf.source (fst(s q)) false u=word (fst(s(S k))) 215200).
 rewrite (PipelineOperandReference.immediate _ _ _ _ L E Acc M Enc ltac:(change (Sequential.fetch env s k i mod 128=19);rewrite <-I;exact O)).
 fold i. rewrite <-I. cbn [Z.eqb Pos.eqb orb] in All. change (NpcDeepLdIqPrf.source (fst(s q)) false u=(if StqFastTypeQBDVersion.read_at (fst(s h)) m (CsrPathIqOperandMap.src x false)=?0 then 0 else NpcDeepLdIqNetworks.read (fst(s q)) (StqFastTypeQBDVersion.read_at (fst(s h)) m (CsrPathIqOperandMap.src x false)))) in All. rewrite (PipelineRegisterVersion.named _ _ _ _ _ _ _ _ _ x false L E R A W) in All. rewrite All.
 change ((if snd (AddMove.version (fst(s k)) k i x)=?0 then 0 else
   NpcDeepLdIqNetworks.read (fst(s q)) (snd (AddMove.version (fst(s k)) k i x)))=
   StqDataVersion.fetch s (AddMove.version (fst(s k)) k i x)).
 destruct (snd (AddMove.version (fst(s k)) k i x)=?0) eqn:Z.
 - unfold StqDataVersion.fetch. rewrite Z. reflexivity.
 - apply (Read O). apply Z.eqb_neq in Z.
   assert (B:0<=NpcDeepLdIqPrf.tag (fst(s q)) false u<128)
    by (unfold NpcDeepLdIqPrf.tag,NpcDeepLdIqPrf.part,pick,ReadZero.t;cbn [offset];exact (bitSlice_bounds 151 158 _)).
   rewrite Tag in B. cbn [version] in B. lia.
Qed.
End PipelineOperandGrant.
