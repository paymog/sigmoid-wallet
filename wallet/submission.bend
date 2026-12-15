import Base

def authorized(network: String, requested: String, checked: String, supplied: String) -> Bool:
  String.eq(network, requested) && String.eq(checked, supplied)
