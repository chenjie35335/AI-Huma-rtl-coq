From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutMatchExtract HumaDutWbRobOrdinary HumaDutWbRobRetained
 HumaDutGprOriginMatch HumaDutGuard.
Import MatchExtract WbRobRetained.
From Huma Require Import HumaDutNpcDeepRelay HumaDutNpcDeepIqHistory.
From Huma Require Import HumaDutFrame HumaDutPipelineBranchRead HumaDutPipelineBranchPorts HumaDutCsrPathIqOperandMap
 HumaDutNpcDeepSrcIssue HumaDutCsrPathIqOperandBranch HumaDutStqFastTypeLink HumaDutNpcDeepRaw HumaDutStqFastTypeQBOrigin
 HumaDutStqWrite HumaDutStqDataVersion HumaDutPipelineRegisterVersion HumaDutPipelineRegisterReference
 HumaDutPipelineSourceValue HumaDutWbRobNonzero HumaDutPriority HumaDutRobDonePhysical HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineWakeSource.
From Huma Require Import HumaDutNpcDeepLdIqNetworks.
From Huma Require Import HumaDutPipelineBruBusyRaw HumaDutPipelineBruBusyLaunch
 HumaDutPipelineBusyDual HumaDutNpcDeepStaTlbBusyEffective HumaDutNpcDeepLdIqWakeRules
 HumaDutPipelineStoreBoth HumaDutPipelineStoreWindow HumaDutPipelineWakeFind HumaDutBus.
Module PipelineBruBusyRead.
Import PipelineBranchPorts.
Theorem sampled init env s j i t m k l b :
 DutTrace.legal init env s (S j) ->
 Priority.event (env j) (env(S j)) (fst(s j)) i ->
 StqFastTypeQNoA.rv32im s (S j) ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 NpcDeepIqHistory.path s t m k l -> (k<Nat.pred j)%nat ->
 (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 let z:=WbRobOrdinary.packet s t m in let x:=GprOriginMatch.insn z in
 StqWrite.cut z 8 1=0 -> StqFastTypeLink.kind z=NpcDeepRaw.classify (x mod 128) ->
 (x mod 128=99 \/ (x mod 128=103 /\ b=false)) ->
 let v:=PipelineRegisterReference.version (fst(s j)) j i x b in
 (0<snd v<128 -> PipelineStoreBoth.pending env s t (snd v) k) ->
 value (fst(s k)) l b=StqDataVersion.fetch s v.
Proof.
 intros L E N A Path K Run z x F Ty Op v D.
 assert (R:StqFastTypeQNoA.rv32im s j) by (intros p n B;apply N;lia).
 assert (T:(S t<k)%nat) by (destruct Path as (a&p&[B _]&_);lia).
 pose proof (prefix _ _ _ _ k L ltac:(lia)) as Lk.
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as Lt.
 pose proof (proj1 (proj2 A)) as Act. pose proof (proj1 Act) as I.
 assert (Running:forall q,(S t<=q<k)%nat -> flag (fst(s q)) PhysicalGuard.running=true)
   by (intros;apply Run;lia).
 destruct (Frame.at_edge _ _ _ _ Lt) as [d H].
 destruct (PipelineBranchRead.wires _ _ _ _ H I
   (PipelineBranchRead.arrived _ _ _ _ _ _ _ Lk Running Path)) as (R1&R2&E1&E2).
 assert (En:cut (packet (fst(s k)) l) (if b then 124 else 125) 1=1).
 { unfold packet. destruct Op as [O|[O ->]];rewrite O in Ty.
   - destruct (CsrPathIqOperandBranch.sent _ _ _ _ _ Lt I O F Ty) as [B C].
     destruct b;[rewrite E2,C;reflexivity|rewrite E1;exact B].
   - apply Z.eqb_eq. pose proof (NpcDeepSrcIssue.trace _ _ _ _ _ _ _ Lk Running Path (or_intror Ty)) as Use.
     change (NpcDeepRelay.src (fst(s k)) l=(StqFastTypeLink.kind z=?2)) in Use. rewrite Ty in Use. exact Use. }
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ Lt ltac:(lia) Act) as (r&U&_).
 destruct (CsrPathIqOperandMap.tags _ _ _ _ _ _ _ Lt Act U R1 R2) as (p&W&Names).
 assert (B:x mod 128<>55) by lia.
 pose proof (Names F b (fun _=>B)) as Name.
 fold z x in Name. rewrite (PipelineRegisterVersion.named _ _ _ _ _ _ _ _ _ x b L E R A W) in Name.
 destruct (PipelineBranchPorts.read _ _ _ _ l b Lk En) as [Range X].
 assert (Tag:Bus.word (fst(s(S t))) (NpcDeepLdIqWakeRules.source b m)=snd v).
 { destruct b;[exact (eq_trans (eq_sym R2) Name)|exact (eq_trans (eq_sym R1) Name)]. }
 unfold packet in Range,X. rewrite Name in Range,X. fold v in Range,X.
 rewrite X. destruct (snd v=?0) eqn:Zero.
 - unfold StqDataVersion.fetch. rewrite Zero. reflexivity.
 - apply Z.eqb_neq in Zero.
   assert (V:0<snd v<128) by lia.
   pose proof (D V) as P.
   assert (Have:NpcDeepStaTlbBusyEffective.inputs env s t (snd v) k).
   { intros y w u H0 Y0. apply (PipelineStoreBoth.resolve _ _ _ _ L N).
     - unfold PipelineWakeFind.stamp. destruct (u<?4)%nat;lia.
     - exact (P y w u H0 Y0). }
   pose proof (PipelineBruBusyRaw.enabled _ _ _ _ _ b Lt I F Op) as Raw.
   pose proof (PipelineBruBusyLaunch.exposed b _ _ _ _ _ _ _ Lk Running Path En Raw) as Exp.
   set (a:=CsrPathIqOperandMap.src x b).
   assert (Q:0<=a<32).
   { unfold a,CsrPathIqOperandMap.src. destruct b;[exact (bitSlice_bounds 20 25 x)|exact (bitSlice_bounds 15 20 x)]. }
   assert (Zv:v=(if a=?0 then (j,0) else StqDataVersion.version (fst(s j)) j i a))
     by (destruct b;reflexivity).
   destruct (a=?0) eqn:Z;[rewrite Zv in Zero;contradiction|].
   apply Z.eqb_neq in Z. rewrite Zv in Tag,V,Have |- *.
   exact (PipelineBusyDual.shared init env s j i t m k a x b L E
    (proj1 (RobPhysical.event _ _ _ _ _ L E)) (StqFastTypeQNoA.plain _ _ _ _ L N) A ltac:(lia) eq_refl T Exp ltac:(lia) V Tag Have).
Qed.
End PipelineBruBusyRead.
