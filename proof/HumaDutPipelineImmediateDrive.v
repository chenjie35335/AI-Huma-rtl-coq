From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbExec.
From Huma Require Import HumaDutStatusBits.
From Huma Require Import HumaDutExAluIssue HumaDutExAluPath3.

From Huma Require Import HumaDutWbRob HumaDutWbRobPacket.

From Huma Require Import HumaDutStqFastTypeQBHeldSelectAlu.

From Huma Require Import HumaDutNpcDeepLdIqFeed HumaDutExAluPath0 HumaDutExAluPath1
 HumaDutExAluPath2 HumaDutExAluPath3 HumaDutExAluPath4 HumaDutExAluPath5.
From Huma Require Import HumaDutStqFastTypeQBFwdAlu HumaDutStqFastTypeQBFwdReady.
From Huma Require Import HumaDutUpperExecution HumaDutPipelineImmediateControl
 HumaDutPipelineImmediateLatch HumaDutPipelineImmediatePacket HumaDutPipelineImmediateTrace
 HumaDutExMulDispatch HumaDutMatchExtract HumaDutExAluDecoder0 HumaDutExAluDecoder1
 HumaDutExAluDecoder2 HumaDutExAluDecoder3 HumaDutExAluDecoder4 HumaDutExAluDecoder5.
From Huma Require Import HumaDutPipelineImmediateOp HumaDutPipelineImmediateEval HumaDutShiftExecution HumaDutLogicExecution HumaDutCompareExecution.
Module PipelineImmediateDrive.
Import StqFastTypeQBFwdAlu StqFastTypeQBFwdReady.
Import UpperExecution StatusBits StqFastTypeQBHeldSelectAlu NpcDeepLdIqFeed.
Lemma drive_with init env s j q u tag c x y l r op (b:bool) :
 DutTrace.legal init env s j -> (0<q<j)%nat -> (u<6)%nat ->
 nth_error (rev WbRob.mapping) u=Some (win u,(l,r)) ->
 flag (fst(s q)) (fire u)=true ->
 (forall v, (q<v<j)%nat -> flag (fst(s v)) (fire u)=false) ->
 (forall v, (q<=v<j)%nat -> flag (fst(s v)) PhysicalGuard.running=true) ->
 PipelineImmediateOp.matches op c -> PipelineImmediateEval.top op (bitSlice c 25 32) ->
 PipelineImmediatePacket.fields_for (packet (fst(s q)) u) c tag b ->
 (op<>PipelineImmediateEval.Plus -> b=false) ->
 PipelineImmediateTrace.imm_bit c=PipelineImmediateEval.immediate op ->
 (if PipelineImmediateEval.immediate op then field (packet (fst(s q)) u) 75 32 else src2 (fst(s q)) u)=y ->
 (if b then word (fst(s q)) (PipelineImmediateLatch.insn_pc u) else src1 (fst(s q)) u)=x ->
 let st:=fst(s j) in flag st (id (WbRob.live (win u)))=true -> selected st u ->
 negb (flag st 236994 && negb (Z.land (pick st 32 (WbRob.slot (win u) 113)) (word st 165934)=?0))=true /\
 WbRobPacket.writes st (win u)=true /\ WbRob.regtag st (win u)=tag /\ PipelineImmediateOp.execution op st (b) x y (id (ArbExec.result r)).
Proof.
 intros L Q U Route Fire Stop Run Match Top Ctrl Mode Sel ImSel B0 st A C.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold PipelineImmediatePacket.fields_for in Ctrl. change MatchExtract.cut with field in Ctrl.
 destruct Ctrl as (Ty&F3&F7&Iw&Imm&Pc&Den&Dest).
 destruct (fields _ _ _ _ _ _ L Q U Fire Stop Run) as [(Tag&X&Y&D&W) (P&F&G&PC&V)].
 unfold PipelineImmediateOp.matches in Match. rewrite F3,Match in D. rewrite F7 in F.
 assert (Top0:PipelineImmediateEval.top op (word (fst(s j)) (id (ExAluIssue.funct (extra u))))) by now rewrite F. rewrite Ty in P. rewrite Iw in W. rewrite Imm,Sel in G.
 rewrite Pc in PC. rewrite Den in V. rewrite Dest in Tag. 
 destruct (PipelineImmediateLatch.latched _ _ _ _ _ _ L Q U Fire Stop Run) as [Pa Pb].
 assert (Right:(if PipelineImmediateEval.immediate op then word st (id (PipelineImmediateLatch.port u false)) 
   else word st (id (ExMulDispatch.src2 (wires u))))=y) by (unfold st;rewrite Pb,Y;exact ImSel).
 assert (Zero:flag st (id (ExAluIssue.pcsel (extra u)))=b)
   by (unfold flag,st;rewrite PC;destruct (b);reflexivity).
 assert (Val:(if b then word st (id (PipelineImmediateLatch.port u true))
    else word st (id (ExMulDispatch.src1 (wires u))))=x) by (unfold st;rewrite Pa,X;exact B0).
 pose proof (f_equal (fun v:option (WbRob.winner * WbRob.lane) =>
    match v with Some (_,(_,route)) => id (ArbExec.result route) | _ => 0 end) Route) as J.
 cbn beta iota in J. rewrite <-J.
 destruct u as [|[|[|[|[|[|u]]]]]];[| | | | | |lia].
 - pose proof (triple _ _ H A C) as E.
   destruct (path0 _ _ H E (proj1 C)) as (_&T&En&_).
   split.
   { change (negb (flag st 236994 && negb (Z.land (field (word st 53201) 113 32) (word st 165934)=?0))=true).
     unfold st. rewrite (mask0 _ _ H E (proj1 C)). exact (clear0 _ _ H E). }
   split;[apply Z.eqb_eq;exact (eq_trans En V)|]. split;[exact (eq_trans T Tag)|].
   destruct (PipelineImmediateControl.decode _ _ _ _ _ op H ExAluDecoder0.wiring PipelineImmediateControl.table0
      (conj D (conj P (conj W (conj G Top0))))) as (Ctrl0&Ctrl1&Ctrl2).
   exact (PipelineImmediateOp.invoke op _ _ _ _ _ _ _ Mode
       Ctrl0 Ctrl1 Ctrl2 Right Zero Val
       (UpperExecution.unit0 _ _ _ _ E (proj1 C))
       (fun k=>LogicExecution.unit0 _ k _ _ E (proj1 C)) (fun k=>CompareExecution.unit0 _ k _ _ E (proj1 C)) (fun k=>ShiftExecution.unit0 _ k _ _ E (proj1 C))).
- pose proof (dual _ _ H (ReadZero.L 53207 322 699) (ReadZero.L 52804 296 96) (ReadZero.L 56811 315 301) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A C) as E.
   destruct (path1 _ _ H E C) as (_&T&En&_).
   split.
   { change (negb (flag st 236994 && negb (Z.land (field (word st 53210) 113 32) (word st 165934)=?0))=true).
     unfold st. rewrite (mask1 _ _ H E C). exact (clear1 _ _ H E). }
   split;[apply Z.eqb_eq;exact (eq_trans En V)|]. split;[exact (eq_trans T Tag)|].
   destruct (PipelineImmediateControl.decode _ _ _ _ _ op H ExAluDecoder1.wiring PipelineImmediateControl.table1
      (conj D (conj P (conj W (conj G Top0))))) as (Ctrl0&Ctrl1&Ctrl2).
   exact (PipelineImmediateOp.invoke op _ _ _ _ _ _ _ Mode
       Ctrl0 Ctrl1 Ctrl2 Right Zero Val
       (UpperExecution.unit1 _ _ _ _ E C)
       (fun k=>LogicExecution.unit1 _ k _ _ E C) (fun k=>CompareExecution.unit1 _ k _ _ E C) (fun k=>ShiftExecution.unit1 _ k _ _ E C)).
 - pose proof (dual _ _ H (ReadZero.L 53215 343 5) (ReadZero.L 52840 296 98) (ReadZero.L 56756 339 154) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A C) as E.
   destruct (path2 _ _ H E C) as (_&T&En&_).
   split.
   { change (negb (flag st 236994 && negb (Z.land (field (word st 53218) 113 32) (word st 165934)=?0))=true).
     unfold st. rewrite (mask2 _ _ H E C). exact (clear2 _ _ H E). }
   split;[apply Z.eqb_eq;exact (eq_trans En V)|]. split;[exact (eq_trans T Tag)|].
   destruct (PipelineImmediateControl.decode _ _ _ _ _ op H ExAluDecoder2.wiring PipelineImmediateControl.table2
      (conj D (conj P (conj W (conj G Top0))))) as (Ctrl0&Ctrl1&Ctrl2).
   exact (PipelineImmediateOp.invoke op _ _ _ _ _ _ _ Mode
       Ctrl0 Ctrl1 Ctrl2 Right Zero Val
       (UpperExecution.unit2 _ _ _ _ E C)
       (fun k=>LogicExecution.unit2 _ k _ _ E C) (fun k=>CompareExecution.unit2 _ k _ _ E C) (fun k=>ShiftExecution.unit2 _ k _ _ E C)).
 - pose proof (dual _ _ H (ReadZero.L 53223 322 703) (ReadZero.L 52877 296 100) (ReadZero.L 56890 315 304) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) A C) as E.
   destruct (path3 _ _ H E C) as (_&T&En&_).
   split.
   { change (negb (flag st 236994 && negb (Z.land (field (word st 53226) 113 32) (word st 165934)=?0))=true).
     unfold st. rewrite (mask3 _ _ H E C). exact (clear3 _ _ H E). }
   split;[apply Z.eqb_eq;exact (eq_trans En V)|]. split;[exact (eq_trans T Tag)|].
   destruct (PipelineImmediateControl.decode _ _ _ _ _ op H ExAluDecoder3.wiring PipelineImmediateControl.table3
      (conj D (conj P (conj W (conj G Top0))))) as (Ctrl0&Ctrl1&Ctrl2).
   exact (PipelineImmediateOp.invoke op _ _ _ _ _ _ _ Mode
       Ctrl0 Ctrl1 Ctrl2 Right Zero Val
       (UpperExecution.unit3 _ _ _ _ E C)
       (fun k=>LogicExecution.unit3 _ k _ _ E C) (fun k=>CompareExecution.unit3 _ k _ _ E C) (fun k=>ShiftExecution.unit3 _ k _ _ E C)).
 - 
   destruct (path4 _ _ H A) as (_&T&En).
   split.
   { change (negb (flag st 236994 && negb (Z.land (field (word st 53232) 113 32) (word st 165934)=?0))=true).
     unfold st. rewrite (mask4 _ _ H A). exact (clear4 _ _ H A). }
   split;[apply Z.eqb_eq;exact (eq_trans En V)|]. split;[exact (eq_trans T Tag)|].
   destruct (PipelineImmediateControl.decode _ _ _ _ _ op H ExAluDecoder4.wiring PipelineImmediateControl.table4
      (conj D (conj P (conj W (conj G Top0))))) as (Ctrl0&Ctrl1&Ctrl2).
   exact (PipelineImmediateOp.invoke op _ _ _ _ _ _ _ Mode
       Ctrl0 Ctrl1 Ctrl2 Right Zero Val
       (UpperExecution.unit4 _ _ _ _ A)
       (fun k=>LogicExecution.unit4 _ k _ _ A) (fun k=>CompareExecution.unit4 _ k _ _ A) (fun k=>ShiftExecution.unit4 _ k _ _ A)).
 - 
   destruct (path5 _ _ H A) as (_&T&En).
   split.
   { change (negb (flag st 236994 && negb (Z.land (field (word st 53237) 113 32) (word st 165934)=?0))=true).
     unfold st. rewrite (mask5 _ _ H A). exact (clear5 _ _ H A). }
   split;[apply Z.eqb_eq;exact (eq_trans En V)|]. split;[exact (eq_trans T Tag)|].
   destruct (PipelineImmediateControl.decode _ _ _ _ _ op H ExAluDecoder5.wiring PipelineImmediateControl.table5
      (conj D (conj P (conj W (conj G Top0))))) as (Ctrl0&Ctrl1&Ctrl2).
   exact (PipelineImmediateOp.invoke op _ _ _ _ _ _ _ Mode
       Ctrl0 Ctrl1 Ctrl2 Right Zero Val
       (UpperExecution.unit5 _ _ _ _ A)
       (fun k=>LogicExecution.unit5 _ k _ _ A) (fun k=>CompareExecution.unit5 _ k _ _ A) (fun k=>ShiftExecution.unit5 _ k _ _ A)).
Qed.
Lemma drive init env s j q u tag c x y l r op :
 DutTrace.legal init env s j -> (0<q<j)%nat -> (u<6)%nat ->
 nth_error (rev WbRob.mapping) u=Some (win u,(l,r)) ->
 flag (fst(s q)) (fire u)=true ->
 (forall v, (q<v<j)%nat -> flag (fst(s v)) (fire u)=false) ->
 (forall v, (q<=v<j)%nat -> flag (fst(s v)) PhysicalGuard.running=true) ->
 PipelineImmediateOp.matches op c -> PipelineImmediateEval.top op (bitSlice c 25 32) ->
 PipelineImmediatePacket.fields (packet (fst(s q)) u) c tag ->
 PipelineImmediateTrace.imm_bit c=PipelineImmediateEval.immediate op ->
 (if PipelineImmediateEval.immediate op then field (packet (fst(s q)) u) 75 32 else src2 (fst(s q)) u)=y ->
 (if PipelineImmediateTrace.pc c then word (fst(s q)) (PipelineImmediateLatch.insn_pc u) else src1 (fst(s q)) u)=x ->
 let st:=fst(s j) in flag st (id (WbRob.live (win u)))=true -> selected st u ->
 negb (flag st 236994 && negb (Z.land (pick st 32 (WbRob.slot (win u) 113)) (word st 165934)=?0))=true /\
 WbRobPacket.writes st (win u)=true /\ WbRob.regtag st (win u)=tag /\ PipelineImmediateOp.execution op st (PipelineImmediateTrace.pc c) x y (id (ArbExec.result r)).
Proof.
 intros L Q U Route Fire Stop Run Match Top Ctrl.
 exact (drive_with init env s j q u tag c x y l r op _ L Q U Route Fire Stop Run Match Top Ctrl
    (PipelineImmediateOp.pc op c Match)).
Qed.
End PipelineImmediateDrive.
