From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutCsrWrite HumaDutCsrIrq.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

Import CsrWrite.

Local Open Scope Z_scope.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutReadZero.

Local Open Scope Z_scope.

Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutPrfBank HumaDutPrfPort.
Import Bus.
Local Open Scope Z_scope.

From Huma Require Import HumaDutNpcDeepLdIqPrf.
From Huma Require Import HumaDutNpcDeepLdIqOperands.
Module NpcDeepStaTlbRead.
Import ReadZero NpcDeepLdIqPrf.
Definition tag st b p:=part st p (offset7 b) 7.
Definition skip st b p:=(part st p (vbit b) 1=?0)||(tag st b p=?0).
Definition source st b p:=if skip st b p then 0 else if flag st (id (byp p)) then word st (id (src p)) else PrfBank.read st (tag st b p).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis U:routed d st.
Variables (b:bool) (p:path).
Hypothesis C:wired b p.
Hypothesis F1:PrfPort.filler (fill1 p).
Hypothesis F2:PrfPort.filler (fill2 p).
Hypothesis F3:PrfPort.filler (junk p).
Lemma slice o w : 0<=o -> 0<w -> o+w<=165 ->
 good d st w (pin p o w) (part st p o w).
Proof.
 intros I W B. exact (good_tap _ _ H w (t (arg p) 165 o) W
   ltac:(split;[exact (proj1 C)|cbn [t offset size];lia])).
Qed.
Lemma field : good d st 7 (pin p (offset7 b) 7) (tag st b p).
Proof. apply slice;destruct b;cbn [offset7];lia. Qed.
Lemma port : word st (id (outp p))=source st b p.
Proof.
 destruct C as (W & Nu & Nz & NB & Ni & Nl & Ns & Nm & Nk & By & Src & Nr & Nt & No).
 destruct field as [A R].
 destruct (NpcDeepLdIqOperands.decode _ _ 0%nat ltac:(lia) _ _ A R) as [J N].
 pose proof (compute _ _ H _ _ _ _ _ _ Nz N) as Zero.
 pose proof (compute _ _ H _ _ _ _ _ _ Ni J) as Ind.
 assert (Z0: PhysicalGuard.read d st (id (blank p)) (skip st b p)).
 { apply (CsrIrq.lor _ _ H _ _ _ _ _ _ _ NB);[|exact Zero].
   apply (compute _ _ H _ _ _ _ _ _ Nu).
   destruct (slice (vbit b) 1 ltac:(destruct b;cbn [vbit];lia) ltac:(lia) ltac:(destruct b;cbn [vbit];lia)) as [X Y].
   unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. fold (ev d st). rewrite Y. 
   assert (part st p (vbit b) 1=0 \/ part st p (vbit b) 1=1) as [->| ->] by lia;reflexivity. }
 destruct (PrfPort.controls _ _ _ _ A Ind) as [Q [G L]].
 pose proof (compute _ _ H _ _ _ _ _ _ Nl L) as K.
 destruct (PrfBank.access _ _ H _ _ A Q) as [V S].
 pose proof (compute _ _ H _ _ _ _ _ _ Ns S) as Raw.
 pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ Nm ltac:(lia) V K Raw (U _ _ _ F1)) as Mid.
 pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ Nk ltac:(lia) V G Mid (U _ _ _ F2)) as Bank.
 pose proof (tap_bit d st H _ _ _ By) as F.
 pose proof (LoadLogic.mux _ _ H _ _ _ 32 _ _ _ _ _ _ Nr
  ltac:(lia) F (PhysicalPc.get _ _ H _ _ _ _ Src) (conj V Bank)) as [B P].
 destruct (U _ _ _ F3) as [v Qj].
 apply (CsrWrite.same d st (id (outp p))). unfold source. 
 split;[destruct (skip st b p);[lia|exact B]|].
 apply (compute _ _ H _ _ _ _ _ _ No).
 apply resize_same;[lia|destruct (skip st b p);[lia|exact B]|].
 destruct (typed _ _ H _ _ _ _ (width_of _ _ _ Nt)) as [L1 [v1 [_ R1]]].
 assert (D:rd d st (id (masked p))=value 32 (if flag st (id (byp p)) then word st (id (src p)) else PrfBank.read st (tag st b p)) \/ skip st b p=true).
 { destruct (skip st b p);[auto|]. left.
   apply (compute _ _ H _ _ _ _ _ _ Nt).
   apply resize_same;[lia|exact B|]. unfold ev,op,node. cbn [evalExpr].
   unfold PhysicalGuard.read,rd in Z0. unfold rd in Qj.  unfold ev,op,node in P. cbn [evalExpr] in P. now rewrite Z0,Qj,P. }
 unfold ev,op,node. cbn [evalExpr]. unfold PhysicalGuard.read,rd in Z0. rewrite Z0.
 destruct (skip st b p);[unfold rd in L1;rewrite L1,R1;reflexivity|].
 destruct D as [D|D];[unfold rd in D;rewrite D;reflexivity|discriminate].
Qed.
End Circuit.
End NpcDeepStaTlbRead.
