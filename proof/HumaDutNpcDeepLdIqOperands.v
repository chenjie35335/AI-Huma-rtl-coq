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
Module NpcDeepLdIqOperands.
Import ReadZero NpcDeepLdIqPrf.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis U:routed d st.
Variables (b:bool) (u:nat).
Hypothesis Range:(u<8)%nat.
Let p:=lane b u.
Lemma slice o w : 0<=o -> 0<w -> o+w<=165 ->
 good d st w (pin p o w) (part st p o w).
Proof.
 intros I W B. exact (good_tap _ _ H w (t (arg p) 165 o) W
   ltac:(split;[exact (proj1 (circuit b u Range))|cbn [t offset size];lia])).
Qed.
Lemma field : good d st 7 (pin p (offset7 b) 7) (tag st b u).
Proof. apply slice;destruct b;cbn [offset7];lia. Qed.
Lemma decode e a : 0<=a<128 -> ev d st e=value 7 a ->
 ev d st (RV.resize 8 (VExprUniOp VUniNeg (RV.resize 8 (join 8 7 (RV.lit 1 0) e))))=value 8 (255-a) /\
 ev d st (RV.resize 1 (VExprUniOp VUniNot e))=value 1 (Z.b2z (a=?0)).
Proof.
 intros A R. unfold ev,join,RV.resize,RV.cast. cbn [evalExpr sfbits]. fold (ev d st). rewrite R.
 assert (K:a=Z.of_nat (Z.to_nat a)) by lia.
 assert (N:(Z.to_nat a<128)%nat) by lia.
 rewrite K. remember (Z.to_nat a) as i. do 128 (destruct i;[split;reflexivity|]). lia.
Qed.
Lemma port : word st (id (outp p))=source st b u.
Proof.
 pose proof (circuit b u Range) as C. change (wired b p) in C.
 destruct C as (W & Nu & Nz & NB & Ni & Nl & Ns & Nm & Nk & By & Src & Nr & Nt & No).
 destruct (special b u Range) as (_ & F1 & F2 & F3).
 destruct field as [A R].
 destruct (decode _ _ A R) as [J N].
 pose proof (compute _ _ H _ _ _ _ _ _ Nz N) as Zero.
 pose proof (compute _ _ H _ _ _ _ _ _ Ni J) as Ind.
 assert (Z0: PhysicalGuard.read d st (id (blank p)) (skip st b u)).
 { apply (CsrIrq.lor _ _ H _ _ _ _ _ _ _ NB);[|exact Zero].
   apply (compute _ _ H _ _ _ _ _ _ Nu).
   destruct (slice (vbit b) 1 ltac:(destruct b;cbn [vbit];lia) ltac:(lia) ltac:(destruct b;cbn [vbit];lia)) as [X Y].
   unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. fold (ev d st). rewrite Y. fold p.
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
 apply (CsrWrite.same d st (id (outp p))). unfold source. fold p.
 split;[destruct (skip st b u);[lia|exact B]|].
 apply (compute _ _ H _ _ _ _ _ _ No).
 apply resize_same;[lia|destruct (skip st b u);[lia|exact B]|].
 destruct (typed _ _ H _ _ _ _ (width_of _ _ _ Nt)) as [L1 [v1 [_ R1]]].
 assert (D:rd d st (id (masked p))=value 32 (if flag st (id (byp p)) then word st (id (src p)) else PrfBank.read st (tag st b u)) \/ skip st b u=true).
 { destruct (skip st b u);[auto|]. left.
   apply (compute _ _ H _ _ _ _ _ _ Nt).
   apply resize_same;[lia|exact B|]. unfold ev,op,node. cbn [evalExpr].
   unfold PhysicalGuard.read,rd in Z0. unfold rd in Qj. fold p in Qj. unfold ev,op,node in P. cbn [evalExpr] in P. now rewrite Z0,Qj,P. }
 unfold ev,op,node. cbn [evalExpr]. unfold PhysicalGuard.read,rd in Z0. rewrite Z0.
 destruct (skip st b u);[unfold rd in L1;rewrite L1,R1;reflexivity|].
 destruct D as [D|D];[unfold rd in D;rewrite D;reflexivity|discriminate].
Qed.
End Circuit.
Lemma operand d st (H:observed d st) (U:routed d st) b u (R:(u<6)%nat) :
 word st (id (outp (lane b u)))=source st b u.
Proof. exact (port d st H U b u ltac:(lia)). Qed.
End NpcDeepLdIqOperands.
