(* Compact elaborated netlists for VerilRocq. Each page is independently
   decodable. Strings encode postfix expressions, never executable code.
   Source and arithmetic policies are in scripts/huma_convert.py. *)
From Coq Require Import List ZArith Uint63 PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
Import ListNotations.
Local Open Scope Z_scope.

Module RV.
#[export] Instance ids : vid_t_c := {| vid_t := Z |}.
#[export] Instance ops : vid_ops := {| vid_eq_dec := Z.eq_dec |}.
Definition expr := @VExpr Z.
Definition lit (w v : Z) : expr :=
  VExprPriLiteral (VPriLiteralNumber (VNumberIntegral (VIntegralHex (Some w) v))).
Definition num := lit 32.
Definition cast w e : expr := VExprCast (num w) e.
Definition resize w e : expr :=
  VExprBinOp VBinBAnd (cast w e) (lit w (2^w-1)).
Definition unary n : option VUniOp :=
  match n with
  | 0 => Some VUniNeg | 1 => Some VUniNot | 2 => Some VUniMinus
  | 3 => Some VUniAnd | 4 => Some VUniOr | 5 => Some VUniXor
  | _ => None end.
Definition binary n : option VBinOp :=
  match n with
  | 0 => Some VBinAdd | 1 => Some VBinSub | 2 => Some VBinMul
  | 3 => Some VBinDiv | 4 => Some VBinRem | 5 => Some VBinEq
  | 6 => Some VBinNEq | 7 => Some VBinLt | 8 => Some VBinLe
  | 9 => Some VBinGt | 10 => Some VBinGe | 11 => Some VBinBAnd
  | 12 => Some VBinBOr | 13 => Some VBinBXor | 14 => Some VBinLAnd
  | 15 => Some VBinLOr | 16 => Some VBinShl | 17 => Some VBinShr
  | 18 => Some VBinSar | _ => None end.

Record equation := Eqn { lhs : Z; width : Z; clocked : bool;
                         address : option expr; rhs : expr }.
Definition stack := (list expr * list equation)%type.
Definition token (c : Uint63.int) (m n : Z) (s : stack) : option stack :=
  let es := fst s in let rows := snd s in
  let push x xs := Some (x::xs, rows) in
  if Uint63.eqb c 118%uint63 then push (VExprId n) es else
  if Uint63.eqb c 99%uint63 then push (lit m n) es else
  if Uint63.eqb c 111%uint63 then push (lit n (2^n-1)) es else
  match es with
  | [] => None
  | x::xs =>
    if Uint63.eqb c 114%uint63 then
      push (VExprPriSelectConstRange x (num (m+n-1)) (num m)) xs else
    if Uint63.eqb c 115%uint63 then push (VExprSystemTfCall VSystemTfSigned [x]) xs else
    if Uint63.eqb c 110%uint63 then push (resize n x) xs else
    if Uint63.eqb c 97%uint63 then push (cast n x) xs else
    if Uint63.eqb c 117%uint63 then
      match unary n with Some op => push (VExprUniOp op x) xs | None => None end else
    match xs with
    | [] =>
      if (Uint63.eqb c 61%uint63 || Uint63.eqb c 33%uint63)%bool
      then Some ([], Eqn m n (Uint63.eqb c 33%uint63) None (resize n x) :: rows)
      else None
    | y::ys =>
      if Uint63.eqb c 64%uint63 then push (VExprPriSelect y x) ys else
      if Uint63.eqb c 35%uint63 then
        match ys with
        | [] => Some ([], Eqn m n true (Some y) (resize n x) :: rows)
        | _ => None end else
      if Uint63.eqb c 98%uint63 then
        match binary n with Some op => push (VExprBinOp op y x) ys | None => None end else
      if Uint63.eqb c 106%uint63 then
        push (VExprBinOp VBinBOr (VExprBinOp VBinShl (cast m y) (num n)) x) ys else
      if Uint63.eqb c 63%uint63 then
        match ys with z::zs => push (VExprCond z y x) zs | [] => None end
      else None
    end
  end.
Definition digit (c : Uint63.int) : Z :=
  let d := Uint63.sub c 48%uint63 in
  if Uint63.eqb d 0%uint63 then 0 else if Uint63.eqb d 1%uint63 then 1 else
  if Uint63.eqb d 2%uint63 then 2 else if Uint63.eqb d 3%uint63 then 3 else
  if Uint63.eqb d 4%uint63 then 4 else if Uint63.eqb d 5%uint63 then 5 else
  if Uint63.eqb d 6%uint63 then 6 else if Uint63.eqb d 7%uint63 then 7 else
  if Uint63.eqb d 8%uint63 then 8 else 9.
Fixpoint scan (page : PrimString.string) (fuel : nat) (i : Uint63.int) (m n : Z)
    (s : stack) : option (list equation) :=
  match fuel with
  | O => match s with ([], rows) => Some (rev_append rows []) | _ => None end
  | S f =>
    let c := PrimString.get page i in
    let next := Uint63.add i 1%uint63 in
    if Uint63.ltb (Uint63.sub c 48%uint63) 10%uint63 then
      scan page f next m (10*n + digit c) s else
    if Uint63.eqb c 44%uint63 then scan page f next n 0 s else
    if Uint63.eqb c 10%uint63 then scan page f next m n s else
    match token c m n s with
    | None => None | Some s' => scan page f next 0 0 s' end
  end.
Definition decode (page : PrimString.string) :=
  scan page (Z.to_nat (Uint63.to_Z (PrimString.length page))) 0%uint63 0 0 ([], []).
Definition dtype w : @VDataType Z :=
  VDataTypeIntVec VLogic (VPackedDimsOne (VDimRange (num (w-1)) (num 0))).
Definition port dir (p : Z * Z) : @VAnsiPortDecl Z :=
  VAnsiPortDeclVar (Some (VVarPortHeaderO (Some dir) (dtype (snd p)))) (fst p).
Definition item (x : @VModuleCommonItem Z) : @VModuleItem Z :=
  VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemCommon x)).
(* Only the LLC tables are unpacked. The generator checks the depth. *)
Definition decl e :=
  let dims := match address e with
    | None => VPackedDimsNil
    | Some _ => VPackedDimsOne (VDimRange (num 4095) (num 0))
    end in
  item (VModuleCommonItemDecl (VModuleGenItemDeclPkg
  (VPkgGenItemDeclData (VDataDeclVarDecl (VVarDeclOne (dtype (width e))
  (VVarDeclAssignsOne (VVarDeclAssignVar (lhs e) dims None))))))).
Definition drive clk e :=
  let l := match address e with
           | None => VExprId (lhs e)
           | Some a => VExprPriSelect (VExprId (lhs e)) a end in
  if clocked e then item (VModuleCommonItemAlways VAlwaysFF (VStatementO
    (VStatementProcTimingControl (VProcTimingControlEvent (VEventControlExpr
      (VEventExprExpr (Some VPosedge) (VExprId clk))))
      (VStatementItemNonblockingAssign l (rhs e)))))
  else item (VModuleCommonItemContAssign
    (VContAssignNet (VAssignsOne (VAssignO l (rhs e))))).
Definition add_page clk p (tail : option (@VModuleItems Z)) :=
  match decode p, tail with
  | Some rows, Some rest =>
      Some (fold_right (fun e acc => VModuleItemsCons (decl e)
        (VModuleItemsCons (drive clk e) acc)) rest rows)
  | _, _ => None end.
Definition circuit clk inputs outputs pages : option (@VModuleDecl Z) :=
  match outputs with
  | [] => None
  | h::tl =>
    let end_items := VModuleItemsOne (drive clk h) in
    let outs := fold_right (fun e acc => VModuleItemsCons (drive clk e) acc) end_items tl in
    let ps := map (port VPortDirectionInput) inputs ++
       map (fun e => port VPortDirectionOutput (lhs e, width e)) outputs in
    match fold_right (add_page clk) (Some outs) pages with
    | Some body => Some (VModuleDeclAnsi 0 VParamPortsNil
        (fold_right VAnsiPortDeclsCons VAnsiPortDeclNil ps) body)
    | None => None end
  end.
End RV.

Definition unpack_pages (pages : list PrimString.string) : option (list RV.equation) :=
  fold_right (fun page rest =>
    match RV.decode page, rest with
    | Some es, Some tail => Some (es ++ tail)
    | _, _ => None end) (Some []) pages.
Definition packed_circuit clk input_pages output_pages pages :=
  match unpack_pages input_pages, unpack_pages output_pages with
  | Some ins, Some outs =>
    RV.circuit clk (map (fun e => (RV.lhs e, RV.width e)) ins) outs pages
  | _, _ => None end.
