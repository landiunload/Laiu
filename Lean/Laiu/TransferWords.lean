namespace Laiu.TransferAnswers

inductive Role where
  | source | recipient
  deriving DecidableEq, Repr

def Role.marker : Role → String
  | .source => "эн"
  | .recipient => "куа"

def Role.other : Role → Role
  | .source => .recipient
  | .recipient => .source

inductive Action where
  | take | give
  deriving DecidableEq, Repr

def Action.word : Action → String
  | .take => "кэ"
  | .give => "му"

def readAction : String → Option Action
  | "кэ" => some .take
  | "му" => some .give
  | _ => none

inductive Item where
  | water | food
  deriving DecidableEq, Repr

def Item.word : Item → String
  | .water => "ил"
  | .food => "вус"

def readItem : String → Option Item
  | "ил" => some .water
  | "вус" => some .food
  | _ => none

end Laiu.TransferAnswers
