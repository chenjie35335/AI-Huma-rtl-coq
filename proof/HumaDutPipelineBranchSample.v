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
Module PipelineBranchSample.
Import PipelineBranchPorts.
Theorem physical init env s j i t m k l b :
 DutTrace.legal init env s (S j) ->
 Priority.event (env j) (env(S j)) (fst(s j)) i ->
 StqFastTypeQNoA.rv32im s j ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 NpcDeepIqHistory.path s t m k l -> (k<Nat.pred j)%nat ->
 (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 let z:=WbRobOrdinary.packet s t m in let x:=GprOriginMatch.insn z in
 StqWrite.cut z 8 1=0 -> StqFastTypeLink.kind z=NpcDeepRaw.classify (x mod 128) ->
 (x mod 128=99 \/ (x mod 128=103 /\ b=false)) ->
 let a:=snd (PipelineRegisterReference.version (fst(s j)) j i x b) in
 0<=a<128 /\ value (fst(s k)) l b=(if a=?0 then 0 else NpcDeepLdIqNetworks.read (fst(s k)) a).
Proof.
 intros L E R A Path K Run z x F Ty Op.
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
 unfold packet in Range,X. rewrite Name in Range,X. exact (conj Range X).
Qed.
Theorem sampled init env s j i t m k l b :
 DutTrace.legal init env s (S j) ->
 Priority.event (env j) (env(S j)) (fst(s j)) i ->
 StqFastTypeQNoA.rv32im s j ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 NpcDeepIqHistory.path s t m k l -> (k<Nat.pred j)%nat ->
 (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 let z:=WbRobOrdinary.packet s t m in let x:=GprOriginMatch.insn z in
 StqWrite.cut z 8 1=0 -> StqFastTypeLink.kind z=NpcDeepRaw.classify (x mod 128) ->
 (x mod 128=99 \/ (x mod 128=103 /\ b=false)) ->
 PipelineWakeSource.ready s j i t k x b ->
 value (fst(s k)) l b=StqDataVersion.fetch s (PipelineRegisterReference.version (fst(s j)) j i x b).
Proof.
 intros L E R A Path K Run z x F Ty Op D.
 assert (T:(S t<k)%nat) by (destruct Path as (a&p&[B _]&_);lia).
 destruct (physical _ _ _ _ _ _ _ _ _ _ L E R A Path K Run F Ty Op) as [Range X]. fold z x in Range,X.
 rewrite X.
 destruct (snd (PipelineRegisterReference.version _ _ _ _ _) =? 0) eqn:Zero.
 - unfold StqDataVersion.fetch. now rewrite Zero.
 - apply Z.eqb_neq in Zero.
   exact (PipelineWakeSource.read init env s j i t m k x b L E A (conj T K) D ltac:(lia)).
Qed.
Theorem operand init env s j i t m k l b :
 DutTrace.legal init env s (S j) ->
 Priority.event (env j) (env(S j)) (fst(s j)) i ->
 StqFastTypeQNoA.rv32im s j ->
 WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t m ->
 NpcDeepIqHistory.path s t m k l -> (k<Nat.pred j)%nat ->
 (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 let z:=WbRobOrdinary.packet s t m in let x:=GprOriginMatch.insn z in
 StqWrite.cut z 8 1=0 -> StqFastTypeLink.kind z=NpcDeepRaw.classify (x mod 128) ->
 (x mod 128=99 \/ (x mod 128=103 /\ b=false)) ->
 PipelineSourceValue.ready s j i k x b ->
 value (fst(s k)) l b=StqDataVersion.fetch s (PipelineRegisterReference.version (fst(s j)) j i x b).
Proof.
 intros L E R A Path K Run z x F Ty Op D.
 exact (sampled _ _ _ _ _ _ _ _ _ _ L E R A Path K Run F Ty Op
   (PipelineWakeSource.direct _ _ _ t _ _ _ D)).
Qed.
End PipelineBranchSample.
