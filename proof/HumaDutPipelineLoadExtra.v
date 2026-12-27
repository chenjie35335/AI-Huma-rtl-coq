From Huma Require Import HumaDutPipelineIntegerWbBits HumaDutPipelineLoadCross.
From Huma Require Import HumaDutPipelineIntegerWbCross.
From Huma Require Import HumaDutPipelinePulseOrigin.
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
From Huma Require Import HumaDutPipelineLoadPrfMux HumaDutPipelineLoadRsIndex
 HumaDutPipelineOperandGrant HumaDutPipelineRegisterVersion HumaDutPipelineLoadAgRoute
 HumaDutPipelineLoadChecker HumaDutFrontTranslation HumaDutPipelineLoadChosen HumaDutChecker.
From Huma Require Import HumaDutPipelineLoadEnSent.
From Huma Require Import HumaDutPipelineLoadBusyLaunch HumaDutNpcDeepStaTlbBusyEffective
 HumaDutPipelineStoreBoth HumaDutPipelineLoadAgDecode HumaDutCsrPathIqRs1 HumaDutPc.
From Huma Require Import HumaDutPipelineLoadOperand HumaDutPipelinePulseFinal HumaDutPipelinePulseCheck HumaDutPipelinePulseRetire HumaDutPipelineLoadPfFinal HumaDutLdEnable HumaDutExLoadAgFinal HumaDutPipelineLoadPaAccept.
From Huma Require Import HumaDutPipelinePulseEvidence HumaDutNpcDeepLdIqNetworks.
From Huma Require Import HumaDutPipelineLoadPaActual HumaDutPipelineLoadFieldOperand
 HumaDutPipelineLoadPaVa HumaDutPipelineLoadFieldMapped HumaDutPipelineLoadField
 HumaDutCsrIrq HumaDutPtwNextRefFault HumaDutWalkNext HumaDutStqStaMode HumaDutNpcNextIndirect.

From Huma Require Import HumaDutPipelineIntegerCross HumaDutPipelineIntegerReplay HumaDutPipelineLoadBase
 HumaDutPipelineRegisterReference HumaDutPipelineWakeFind HumaDutLdOwnerRead HumaDutNpcDeepLdIqHistory.
Module PipelineLoadExtra.
Import PipelineWakeFind PipelineLoadBase.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis Tr:LdEnable.trap old=false.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Let n:=RobPhysical.index old i.
Let operand:=StqDataVersion.fetch s (AddMove.version old j i x).
Let base:=snd (AddMove.version old j i x).

Definition harmful:=exists k b h a m l,PipelinePulseFinal.route env s j k b h a m l /\
 base<>0 /\ PipelinePulseEvidence.hit env s h base (Nat.pred a) /\
 exists p d z,(p<Nat.pred a /\ z<18)%nat /\ pulse s h base p d z /\ PipelinePulseOrigin.conflict s p z d /\
 PipelineIntegerWbCross.changed s (stamp p z) (Nat.pred a) (fst (AddMove.version old j i x)) d base /\
 PipelineIntegerWbBits.extra s (stamp p z) (AddMove.version old j i x) (PipelineIntegerWbBits.address old i).
Lemma iff_harmful:PipelineLoadCross.harmful env s j <-> harmful.
Proof.
 unfold PipelineLoadCross.harmful. fold old i x base operand. rewrite PipelineIntegerWbBits.modulus.
 split;intros (k&b&h&a&m&l&R&NZ&Hit&p&d&z&T&P&G&C&D);
   exists k,b,h,a,m,l;refine (conj R (conj NZ (conj Hit _)));exists p,d,z;
   refine (conj T (conj P (conj G (conj C _)))).
 - exact (proj1 (PipelineIntegerWbBits.extra_iff s (stamp p z) (Nat.pred a) d (AddMove.version old j i x)
     _ NZ (PipelineIntegerWbBits.addr_width old i) C) D).
 - exact (proj2 (PipelineIntegerWbBits.extra_iff s (stamp p z) (Nat.pred a) d (AddMove.version old j i x)
     _ NZ (PipelineIntegerWbBits.addr_width old i) C) D).
Qed.
Lemma changed:harmful -> PipelineLoadFieldOperand.changed env s j.
Proof. intro X. exact (PipelineLoadCross.changed _ _ _ (proj2 iff_harmful X)). Qed.
Theorem exact:CsrIrq.arbitration old st -> (PipelineLoadField.address env s j <-> ~harmful).
Proof. intro Arb. rewrite <-iff_harmful. exact (PipelineLoadCross.exact _ _ _ _ L E N0 Tr K Arb). Qed.
End Report.
End PipelineLoadExtra.
