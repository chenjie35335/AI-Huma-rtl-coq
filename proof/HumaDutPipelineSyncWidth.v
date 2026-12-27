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

From Huma Require Import HumaDutPipelineSyncOpcode HumaDutPipelineSyncFetch HumaDutPipelineTrapStepRecords
 HumaDutStqProtocol HumaDutCsrIrq HumaDutPipelineAccess HumaDutPipelineSv32Store HumaDutPipelineSv32Load.
Module PipelineSyncWidth.
Definition reserved x:=
 (x mod 128=35 /\ 3<=LoadHistory.funct3 x) \/
 (x mod 128=3 /\ (LoadHistory.funct3 x=3 \/ 6<=LoadHistory.funct3 x)) \/
 (x mod 128=47 /\ bitSlice x 27 32=2).
Lemma widths x (ld:bool):
 (if ld then x mod 128=3 \/ (x mod 128=47 /\ bitSlice x 27 32=2) else x mod 128=35) ->
 (if ld then LoadHistory.loads (LoadHistory.key x)=true else StqProtocol.stores (LoadHistory.key x)=true) <-> ~reserved x.
Proof.
 assert (O:LoadHistory.opcode x=x mod 128).
 { unfold LoadHistory.opcode. rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. reflexivity. }
 assert (B:0<=LoadHistory.funct3 x<8) by exact (bitSlice_bounds 12 15 _).
 unfold reserved,LoadHistory.key. rewrite O.
 set (f:=LoadHistory.funct3 x) in *.
 destruct ld;[intros [X|[X Y]]|intro X];rewrite X;
 assert (f=0 \/ f=1 \/ f=2 \/ f=3 \/ f=4 \/ f=5 \/ f=6 \/ f=7) as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]] by lia;
 split;try discriminate;try reflexivity;intros;lia.
Qed.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let tag:=word old 89888.
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Definition gap:=reserved x.
Definition needs:=~gap /\ PipelineAccess.aligned env s j /\
 (if tag=?16 then PipelineSv32Store.permit old i=false else PipelineSv32Load.permit old i=false).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis Y:CsrIrq.synchronous old=true.
Theorem exact:PipelineTrapStepRecords.page s j -> (PipelineSyncFetch.access env s j <-> needs).
Proof.
 intros [T|T];unfold PipelineSyncFetch.access,needs,gap;fold old i x tag;fold old tag in T;rewrite T;cbn [Z.eqb Pos.eqb].
 - pose proof (widths x false (PipelineSyncOpcode.encoded _ _ _ _ false L N E Y T)) as W. cbn beta iota in W. now rewrite W.
 - pose proof (widths x true (PipelineSyncOpcode.encoded _ _ _ _ true L N E Y T)) as W. cbn beta iota in W. now rewrite W.
Qed.
End Trace.
End PipelineSyncWidth.
