From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadReport HumaDutStqFastTypeStore HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadPayload.
From Huma Require Import HumaDutStqDataVersion HumaDutAddMove.
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgIssue HumaDutExLoadLast
 HumaDutExLoadRetire HumaDutPipelineLoadEffective HumaDutPipelineLoadPaHistory HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineLoadPaRoute HumaDutPipelineLoadAgOwner
 HumaDutPipelineLoadAgSent HumaDutPipelineLoadAgLatch HumaDutPipelineLoadAgStay HumaDutCsrPathFlow
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutGprOriginLink HumaDutGprLastOp
 HumaDutStqFastTypeRetire HumaDutWbRobNonzero HumaDutGprPositive HumaDutWbRobOrdinary
 HumaDutOrdinaryEntry HumaDutStqWrite.
From Huma Require Import HumaDutPipelineLoadPaAccept HumaDutExLoadAgFinal.
Module PipelineLoadAgRoute.
Lemma f3 x: x mod 128=3 -> LoadHistory.funct3 (LoadHistory.key x)=LoadHistory.funct3 x.
Proof.
 intro K. unfold LoadHistory.key,LoadHistory.opcode.
 assert (X:bitSlice x 0 7=3) by exact (eq_trans (StqWrite.cut_zero _ 7 ltac:(lia)) K).
 rewrite X. assert (B:0<=LoadHistory.funct3 x<8) by exact (bitSlice_bounds 12 15 _).
 remember (LoadHistory.funct3 x) as a. assert (a=0 \/ a=1 \/ a=2 \/ a=3 \/ a=4 \/ a=5 \/ a=6 \/ a=7) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];try lia;reflexivity.
Qed.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Hypothesis S0:PipelineLoadReport.safe env s j.

Let n:=RobPhysical.index old i.
Let operand:=StqDataVersion.fetch s (AddMove.version old j i x).
Definition prerequisites :=
 exists k b, ExLoadLast.final s j (ExLoadRetire.robno old i) k b /\
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 word (fst(s k)) (LdOwnerRead.ff q 8)=1 /\
 (forall h m a l, ExLoadAgHistory.paired s k q (S h) a ->
 WbRobNonzero.allocated_lane s j n h m -> PipelineLoadAgOwner.issued env s a q h m l ->
 PipelineLoadAgLatch.rs (fst(s(Nat.pred a))) l=operand) /\
 forall h a p,ExLoadAgHistory.paired s k q (S h) a -> PipelineLoadPaHistory.last s q a k p ->
 PipelineLoadPaRoute.mapped (fst(s p)) old i q (PipelineLoadEffective.address env s j).
Lemma source k b: ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in
 (forall h m a l, ExLoadAgHistory.paired s k q (S h) a ->
 WbRobNonzero.allocated_lane s j n h m -> PipelineLoadAgOwner.issued env s a q h m l ->
 PipelineLoadAgLatch.rs (fst(s(Nat.pred a))) l=operand) ->
 ExLoadRetire.robno old i=Z.of_nat n /\
 exists h m a, ExLoadAgHistory.paired s k q (S h) a /\
 WbRobNonzero.allocated_lane s j n h m /\
 snd (ExLoadAgFinal.source s a q)=LoadHistory.funct3 (LoadHistory.key x) /\
 PipelineLoadPaAccept.va (fst(s a)) q=PipelineLoadEffective.address env s j.
Proof.
 intros Fin. cbv zeta. intros Rs.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (B & V & _).
 pose proof (proj1 (RobPort.coordinates _ _ V B)) as J. fold i old n in J.
 pose proof (StqFastTypeStore.load_opcode _ K) as O.
 assert (NZ:GprOrigin.source s j i<>0) by (intro Z;unfold x in O;rewrite Z in O;discriminate).
 assert (Tag:ExLoadRetire.robno old i=Z.of_nat n).
 { destruct j;[contradiction|]. exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ P B)
     (GprOriginLink.retained _ _ _ _ n P J NZ)). }
 rewrite Tag in Fin. destruct Fin as [T [W U]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) P ltac:(lia)) as Lk.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 assert (NK:StqFastTypeQPlain.no_atomic s (S k)) by (intros t l H;apply NA;lia).
 destruct (PipelineLoadAgOwner.writer _ _ _ _ _ _ Lk NK W) as (h&m&a&l&Pa&Alloc&D).
 assert (A:WbRobNonzero.allocated_lane s j n h m).
 { destruct Alloc as [[T0 [Y No]] M]. split;[|exact M]. split;[lia|]. split;[exact Y|].
   intros u R. destruct (le_lt_dec (S k) u) as [Gt|Lt];[|apply No;lia].
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u P ltac:(lia))) as [d H].
   exact (PipelineLoadAgStay.kept _ _ _ H J (U u ltac:(lia))). }
 pose proof (Rs _ _ _ _ Pa A D) as Val.
 pose proof (GprLastOp.allocated _ _ _ _ n h m P J A NZ) as Y.
 change (GprOrigin.source s j i=WbRobOrdinary.packet s h m) in Y.
 pose proof (GprPositive.no_fault _ _ _ _ _ P B (StqFastTypeRetire.clean _ _ _ _ _ L B E
   (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I)))) as Fault.
 pose proof A as A0. destruct A as [[Time _] [[M _] _]].
 pose proof (WbRobRetained.prefix _ _ _ _ h P ltac:(lia)) as Lh.
 unfold x in O. rewrite Y in O,Fault.
 pose proof (PipelineLoadAgSent.value _ _ _ _ _ Lh M O Fault) as Imm.
 pose proof (PipelineLoadAgSent.f3 _ _ _ _ _ Lh M O Fault) as Fn.
 destruct D as (_&_&_&_&_&VA&C).
 split;[exact Tag|]. exists h,m,a. split;[exact Pa|]. split;[exact A0|]. split.
 - rewrite C, f3 by exact (StqFastTypeStore.load_opcode _ K). fold i x. unfold x. rewrite Y. exact Fn.
 - rewrite VA,Val. change (CsrPathFlow.wb CsrPathFlow.Imm (fst(s h)) m=PipelineLoadAgSent.imm (GprOriginMatch.insn (WbRobOrdinary.packet s h m))) in Imm.
 rewrite Imm,<- Y. unfold PipelineLoadAgSent.imm. rewrite Z.add_mod_idemp_r by lia. reflexivity.
Qed.
Theorem route : prerequisites -> PipelineLoadPaRoute.supplied env s j.
Proof.
 intros (k&b&Fin&Valid&Rs&Map).
 destruct (source k b Fin Rs) as (_&h&m&a&Pa&_&Fn&VA).
 exists k,b,(S h),a. split;[exact Fin|]. split;[exact Pa|]. split;[exact Fn|].
 split;[exact Valid|]. split;[exact VA|]. intros p Z;exact (Map _ _ _ Pa Z).
Qed.
Theorem origin:prerequisites -> PipelineLoadPayload.origin env s j.
Proof. intro R. exact (PipelineLoadPaRoute.origin _ _ _ _ L E N F I K S0 (route R)). Qed.
End Report.
End PipelineLoadAgRoute.

